-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.EnergySpace
public import NavierStokesPrevalence.Defs.NavierStokes
public import NavierStokesPrevalence.Defs.CitedCIJP
public import NavierStokesPrevalence.Defs.TextbookInputs
public import NavierStokesPrevalence.Proofs.EnergySpaceProps
public import NavierStokesPrevalence.Proofs.LebesgueDiff
public import NavierStokesPrevalence.Proofs.HaarNullPrevalence
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal NNReal Pointwise
open MeasureTheory Filter Topology TopologicalSpace

/-! ## Section 7: Space-Time `L²` Embedding, Multi-Center Holder Separation, and Infinite `dimH` -/

namespace LaneA

/-! ### Part 1: Isometric Embedding of Weakly Continuous Bounded Flows into `SpaceTimeL2 T` -/

/-- Any orthonormal subset of a separable normed space is countable. -/
private lemma countable_of_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SeparableSpace E] {w : Set E} (hw : Orthonormal ℝ ((↑) : w → E)) :
    w.Countable := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have hpick : ∀ x : w, ∃ d ∈ D, dist (x : E) d < (1 / 2 : ℝ) := by
    intro x
    have hne : (Metric.ball (x : E) (1 / 2) ∩ D).Nonempty :=
      hD_dense.inter_open_nonempty _ Metric.isOpen_ball (Metric.nonempty_ball.mpr (by norm_num))
    rcases hne with ⟨d, hdB, hdD⟩
    exact ⟨d, hdD, by simpa [dist_comm] using Metric.mem_ball.mp hdB⟩
  choose f hfD hfdist using hpick
  have hinj : Function.Injective (fun x : w => (⟨f x, hfD x⟩ : D)) := by
    intro x y hxy
    have hfeq : f x = f y := congrArg Subtype.val hxy
    by_contra hne
    have hdist_xy : dist (x : E) (y : E) = Real.sqrt 2 := by
      rw [dist_eq_norm]
      have hsq : ‖(x : E) - (y : E)‖ ^ 2 = 2 := by
        rw [norm_sub_sq_real, hw.1 x, hw.1 y, hw.2 hne]
        ring
      have hnn : 0 ≤ ‖(x : E) - (y : E)‖ := norm_nonneg _
      rw [← Real.sqrt_sq hnn, hsq]
    have htri : dist (x : E) (y : E) < 1 := by
      calc dist (x : E) (y : E) ≤ dist (x : E) (f x) + dist (f x) (y : E) := dist_triangle _ _ _
        _ = dist (x : E) (f x) + dist (y : E) (f y) := by rw [hfeq, dist_comm (f y) (y : E)]
        _ < 1 / 2 + 1 / 2 := add_lt_add (hfdist x) (hfdist y)
        _ = 1 := by ring
    have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have : Countable D := hD_count.to_subtype
  exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)

/-- Closed linear span of `{ u q | q ∈ ℚ ∩ (0, T) }` inside `H = EnergySpace`. -/
private noncomputable def trajSubmodule (u : ℝ → EnergySpace) (T : ℝ) :
    Submodule ℝ EnergySpace :=
  (Submodule.span ℝ (u '' ((Rat.cast '' (Set.univ : Set ℚ)) ∩ Set.Ioo (0 : ℝ) T))).topologicalClosure

/-- Every `u t` for `t ∈ (0, T)` lies in `trajSubmodule u T` whenever `u` is weakly continuous on `(0, ∞)`. -/
private lemma mem_trajSubmodule_of_weakContinuous {u : ℝ → EnergySpace} {T : ℝ}
    (hweak : ∀ φ : EnergySpace, ContinuousOn (fun t : ℝ => inner ℝ (u t) φ) (Set.Ioi 0))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    u t ∈ trajSubmodule u T := by
  let K : Submodule ℝ EnergySpace := trajSubmodule u T
  have hK_closed : IsClosed (K : Set EnergySpace) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  change u t ∈ K
  rw [← Submodule.orthogonal_orthogonal (K := K)]
  rw [Submodule.mem_orthogonal]
  intro φ hφ
  -- `s ↦ inner ℝ (u s) φ` is continuous on `(0, T)` and vanishes on `ℚ ∩ (0, T)`
  have hcont_Ioo : ContinuousOn (fun s : ℝ => inner ℝ (u s) φ) (Set.Ioo (0 : ℝ) T) :=
    (hweak φ).mono (fun s hs => hs.1)
  have hzero_rat : ∀ q : ℚ, (q : ℝ) ∈ Set.Ioo (0 : ℝ) T → inner ℝ (u (q : ℝ)) φ = 0 := by
    intro q hq
    have hmemK : u (q : ℝ) ∈ K := by
      apply Submodule.le_topologicalClosure
      apply Submodule.subset_span
      exact ⟨(q : ℝ), ⟨⟨q, Set.mem_univ q, rfl⟩, hq⟩, rfl⟩
    exact (Submodule.mem_orthogonal _ _).mp hφ (u (q : ℝ)) hmemK
  -- Pick a sequence of rationals in `(0, T)` converging to `t`
  have ht_cl : t ∈ closure ((Rat.cast '' (Set.univ : Set ℚ)) ∩ Set.Ioo (0 : ℝ) T) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let a : ℝ := max 0 (t - ε / 2)
    let b : ℝ := min T (t + ε / 2)
    have hab : a < b := by
      simp only [a, b, lt_min_iff, max_lt_iff]
      exact ⟨⟨ht.1.trans ht.2, by linarith [ht.2, hε]⟩, ⟨by linarith [ht.1, hε], by linarith [hε]⟩⟩
    obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
    refine ⟨(q : ℝ), ⟨⟨q, Set.mem_univ q, rfl⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · exact (le_max_left 0 (t - ε / 2)).trans_lt hqa
    · exact hqb.trans_le (min_le_left T (t + ε / 2))
    · rw [Real.dist_eq, abs_lt]
      have h1 : t - ε / 2 < (q : ℝ) := (le_max_right 0 (t - ε / 2)).trans_lt hqa
      have h2 : (q : ℝ) < t + ε / 2 := hqb.trans_le (min_le_right T (t + ε / 2))
      constructor <;> linarith
  have hcont_at : ContinuousAt (fun s : ℝ => inner ℝ (u s) φ) t :=
    hcont_Ioo.continuousAt (isOpen_Ioo.mem_nhds ht)
  have hmem_zero : inner ℝ (u t) φ ∈ ({0} : Set ℝ) := by
    have hmap := mem_closure_image hcont_at ht_cl
    have hsub : (fun s : ℝ => inner ℝ (u s) φ) ''
        ((Rat.cast '' (Set.univ : Set ℚ)) ∩ Set.Ioo (0 : ℝ) T) ⊆ ({0} : Set ℝ) := by
      rintro _ ⟨s, ⟨⟨q, _, rfl⟩, hs⟩, rfl⟩
      exact hzero_rat q hs
    exact (closure_minimal hsub isClosed_singleton) hmap
  simpa [real_inner_comm] using hmem_zero

/-- `trajSubmodule u T` is separable (closure of `ℚ`-span of a countable generating set). -/
private lemma separableSpace_trajSubmodule (u : ℝ → EnergySpace) (T : ℝ) :
    SeparableSpace (trajSubmodule u T) := by
  let S : Set EnergySpace := u '' ((Rat.cast '' (Set.univ : Set ℚ)) ∩ Set.Ioo (0 : ℝ) T)
  have hS_count : S.Countable :=
    ((Set.countable_univ.image (Rat.cast : ℚ → ℝ)).mono Set.inter_subset_left).image u
  have : Countable S := hS_count.to_subtype
  let evalList : List (ℚ × S) → EnergySpace := fun L =>
    (L.map fun p => (p.1 : ℝ) • (p.2 : EnergySpace)).sum
  have heval_mem : ∀ L : List (ℚ × S), evalList L ∈ trajSubmodule u T := by
    intro L
    induction L with
    | nil => exact (trajSubmodule u T).zero_mem
    | cons p rest ih =>
        change (p.1 : ℝ) • (p.2 : EnergySpace) + evalList rest ∈ trajSubmodule u T
        refine (trajSubmodule u T).add_mem ?_ ih
        exact (trajSubmodule u T).smul_mem (p.1 : ℝ)
          (Submodule.le_topologicalClosure _ (Submodule.subset_span p.2.2))
  let D : Set (trajSubmodule u T) := Set.range fun L : List (ℚ × S) => ⟨evalList L, heval_mem L⟩
  refine ⟨⟨D, Set.countable_range _, ?_⟩⟩
  rw [Metric.dense_iff]
  intro x ε hε
  -- `x.1 ∈ closure (Submodule.span ℝ S)`, so pick `y ∈ Submodule.span ℝ S` with `dist x.1 y < ε / 2`
  have hx_cl : x.1 ∈ closure (Submodule.span ℝ S : Set EnergySpace) := x.2
  rw [Metric.mem_closure_iff] at hx_cl
  obtain ⟨y, hy_span, hxy⟩ := hx_cl (ε / 2) (half_pos hε)
  -- Approximate `y ∈ Submodule.span ℝ S` within `ε / 2` by `evalList L`
  have happrox : ∀ z ∈ Submodule.span ℝ S, ∀ δ : ℝ, 0 < δ →
      ∃ L : List (ℚ × S), dist z (evalList L) < δ := by
    intro z hz
    refine Submodule.span_induction (p := fun z _ => ∀ δ : ℝ, 0 < δ →
        ∃ L : List (ℚ × S), dist z (evalList L) < δ) ?_ ?_ ?_ ?_ hz
    · intro s hs δ hδ
      refine ⟨[(1, ⟨s, hs⟩)], ?_⟩
      simp [evalList, hδ]
    · intro δ hδ
      exact ⟨[], by simpa [evalList] using hδ⟩
    · intro z1 z2 _ _ ih1 ih2 δ hδ
      obtain ⟨L1, hL1⟩ := ih1 (δ / 2) (half_pos hδ)
      obtain ⟨L2, hL2⟩ := ih2 (δ / 2) (half_pos hδ)
      refine ⟨L1 ++ L2, ?_⟩
      have hev_app : evalList (L1 ++ L2) = evalList L1 + evalList L2 := by
        simp [evalList]
      rw [hev_app, dist_eq_norm]
      have hrew : (z1 + z2) - (evalList L1 + evalList L2) =
          (z1 - evalList L1) + (z2 - evalList L2) := by abel
      rw [hrew]
      calc ‖(z1 - evalList L1) + (z2 - evalList L2)‖
          ≤ ‖z1 - evalList L1‖ + ‖z2 - evalList L2‖ := norm_add_le _ _
        _ = dist z1 (evalList L1) + dist z2 (evalList L2) := by simp [dist_eq_norm]
        _ < δ / 2 + δ / 2 := add_lt_add hL1 hL2
        _ = δ := by ring
    · intro r z _ ih δ hδ
      by_cases hr : r = 0
      · subst hr
        exact ⟨[], by simpa [evalList] using hδ⟩
      · have hr_pos : 0 < |r| := abs_pos.mpr hr
        obtain ⟨L, hL⟩ := ih (δ / (2 * |r|)) (by positivity)
        let C : ℝ := ‖evalList L‖ + 1
        have hC_pos : 0 < C := by positivity
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r - δ / (2 * C) < r + δ / (2 * C) by
          have : 0 < δ / (2 * C) := by positivity
          linarith)
        have hev_smul_all : ∀ (M : List (ℚ × S)),
            evalList (M.map fun p => (q * p.1, p.2)) = (q : ℝ) • evalList M := by
          intro M
          induction M with
          | nil => simp [evalList]
          | cons p rest ihM =>
              simp only [evalList, List.map_cons, List.sum_cons, Rat.cast_mul, smul_add, mul_smul]
              exact congrArg ((q : ℝ) • (p.1 : ℝ) • (p.2 : EnergySpace) + ·) ihM
        let Lq : List (ℚ × S) := L.map fun p => (q * p.1, p.2)
        have hev_smul : evalList Lq = (q : ℝ) • evalList L := hev_smul_all L
        refine ⟨Lq, ?_⟩
        rw [hev_smul, dist_eq_norm]
        have hrew : r • z - (q : ℝ) • evalList L =
            r • (z - evalList L) + (r - (q : ℝ)) • evalList L := by
          module
        rw [hrew]
        have h1 : ‖r • (z - evalList L)‖ < δ / 2 := by
          rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
          calc |r| * dist z (evalList L) < |r| * (δ / (2 * |r|)) := mul_lt_mul_of_pos_left hL hr_pos
            _ = δ / 2 := by field_simp [hr_pos.ne']
        have h2 : ‖(r - (q : ℝ)) • evalList L‖ < δ / 2 := by
          rw [norm_smul, Real.norm_eq_abs]
          have habs : |r - (q : ℝ)| < δ / (2 * C) := by
            rw [abs_lt]; constructor <;> linarith
          calc |r - (q : ℝ)| * ‖evalList L‖
              ≤ |r - (q : ℝ)| * C := mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) (abs_nonneg _)
            _ < (δ / (2 * C)) * C := mul_lt_mul_of_pos_right habs hC_pos
            _ = δ / 2 := by field_simp [hC_pos.ne']
        calc ‖r • (z - evalList L) + (r - (q : ℝ)) • evalList L‖
            ≤ ‖r • (z - evalList L)‖ + ‖(r - (q : ℝ)) • evalList L‖ := norm_add_le _ _
          _ < δ / 2 + δ / 2 := add_lt_add h1 h2
          _ = δ := by ring
  obtain ⟨L, hL⟩ := happrox y hy_span (ε / 2) (half_pos hε)
  refine ⟨⟨evalList L, heval_mem L⟩, ?_, ⟨L, rfl⟩⟩
  rw [Metric.mem_ball]
  change dist (evalList L) x.1 < ε
  calc dist (evalList L) x.1 ≤ dist (evalList L) y + dist y x.1 := dist_triangle _ _ _
    _ = dist y (evalList L) + dist x.1 y := by rw [dist_comm (evalList L) y, dist_comm y x.1]
    _ < ε / 2 + ε / 2 := add_lt_add hL hxy
    _ = ε := by ring

/-- Pythagorean identity for finite orthonormal linear combinations. -/
private lemma norm_sq_sum_smul_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [DecidableEq ι] {e : ι → E} (he : Orthonormal ℝ e) (s : Finset ι) (c : ι → ℝ) :
    ‖∑ i ∈ s, c i • e i‖ ^ 2 = ∑ i ∈ s, (c i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he.1 i]
    ring
  · intro j _ hji
    rw [real_inner_smul_left, real_inner_smul_right, he.2 hji.symm]
    ring
  · intro hni; exact absurd hi hni

/-- Pythagorean identity for finite orthonormal sums in a real inner product space. -/
private lemma norm_sq_sub_orthonormal_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [DecidableEq ι] {e : ι → E} (he : Orthonormal ℝ e) (s : Finset ι) (x : E) :
    ‖x - ∑ i ∈ s, inner ℝ x (e i) • e i‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ s, (inner ℝ x (e i)) ^ 2 := by
  have hsum_norm : ‖∑ i ∈ s, inner ℝ x (e i) • e i‖ ^ 2 = ∑ i ∈ s, (inner ℝ x (e i)) ^ 2 :=
    norm_sq_sum_smul_orthonormal he s (fun i => inner ℝ x (e i))
  have hinner : inner ℝ x (∑ i ∈ s, inner ℝ x (e i) • e i) = ∑ i ∈ s, (inner ℝ x (e i)) ^ 2 := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, sq]
  rw [norm_sub_sq_real, hsum_norm, hinner]
  ring

/-- `L²((0, T) × ℝ³)` norm squared equals the iterated integral `∫_0^T ∫_{ℝ³} ‖F(t, x)‖² dx dt`. -/
lemma norm_sq_spaceTimeL2_eq_iterated {T : ℝ} (F : SpaceTimeL2 T) :
    ‖F‖ ^ 2 = ∫ t in Set.Ioo (0 : ℝ) T, ∫ x : Space3, ‖F (t, x)‖ ^ 2 := by
  have h1 : inner ℝ F F = ∫ tx, inner ℝ (F tx) (F tx) ∂(SpaceTimeMeasure T) := L2.inner_def F F
  rw [real_inner_self_eq_norm_sq F] at h1
  have h2 : ∫ tx, ‖F tx‖ ^ 2 ∂(SpaceTimeMeasure T) = ‖F‖ ^ 2 := by
    rw [h1]
    refine integral_congr_ae (Eventually.of_forall fun tx => ?_)
    exact (real_inner_self_eq_norm_sq (F tx)).symm
  rw [← h2]
  exact integral_prod (μ := volume.restrict (Set.Ioo (0 : ℝ) T)) (ν := (volume : Measure Space3))
    (fun tx : ℝ × Space3 => ‖F tx‖ ^ 2) ((Lp.memLp F).norm.integrable_sq)

/-- Finite sums in `Lp` evaluate pointwise a.e. as sums of representatives. -/
lemma lp_coeFn_finset_sum {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {ι : Type*} (s : Finset ι) (f : ι → Lp E 2 μ) :
    ((∑ i ∈ s, f i : Lp E 2 μ) : α → E) =ᵐ[μ] fun x => ∑ i ∈ s, (f i : α → E) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      filter_upwards [Lp.coeFn_zero E 2 μ] with x hx
      change ((0 : Lp E 2 μ) : α → E) x = 0
      rw [hx]; rfl
  | @insert a s ha ih =>
      filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← hx2]
      exact hx1

lemma enorm_rpow_two_eq_ofReal (v : Space3) :
    ‖v‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖v‖ ^ 2) := by
  rw [← ofReal_norm, ← Real.rpow_two, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg v) (by norm_num)]

/-- If `U_seq → U` in `SpaceTimeL2 T`, `U_seq N (t, ·) =ᵐ (projSum N t).1` for a.e. `t ∈ (0, T)`,
and `‖u t - projSum N t‖² → 0` for every `t ∈ (0, T)`, then `U (t, ·) =ᵐ (u t).1` for a.e. `t`. -/
private lemma ae_section_eq_of_approx_tendsto {T : ℝ}
    (u : ℝ → EnergySpace) (projSum : ℕ → ℝ → EnergySpace)
    (U_seq : ℕ → SpaceTimeL2 T) (U : SpaceTimeL2 T)
    (hU_lim : Tendsto U_seq atTop (𝓝 U))
    (hU_sec : ∀ N : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
      ∀ᵐ x : Space3, U_seq N (t, x) = ((projSum N t).1 : Space3 → Space3) x)
    (htail_tend : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      Tendsto (fun N => ‖u t - projSum N t‖ ^ 2) atTop (𝓝 0)) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
      ∀ᵐ x : Space3, U (t, x) = (u t).1 x := by
  have hnorm_tend : Tendsto (fun n => ‖U - U_seq n‖ ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => ‖U_seq n - U‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hU_lim
    have h1 : Tendsto (fun n => ‖U - U_seq n‖) atTop (𝓝 0) :=
      h0.congr fun n => norm_sub_rev (U_seq n) U
    simpa only [zero_pow (by norm_num : 2 ≠ 0)] using h1.pow 2
  have hfast : ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧ ‖U - U_seq n‖ ^ 2 ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hev := (hnorm_tend.eventually (gt_mem_nhds hpos)).and (Filter.eventually_ge_atTop k)
    obtain ⟨n, hn1, hn2⟩ := hev.exists
    exact ⟨n, hn2, hn1.le⟩
  choose φ hφ_ge hφ using hfast
  let g_err : ℕ → ℝ → ℝ≥0∞ := fun k t => ∫⁻ x : Space3, ‖(U - U_seq (φ k)) (t, x)‖ₑ ^ (2 : ℝ)
  have hg_meas : ∀ k : ℕ, AEMeasurable (g_err k) (volume.restrict (Set.Ioo (0 : ℝ) T)) := fun k =>
    ((Lp.aestronglyMeasurable (U - U_seq (φ k))).enorm.pow_const 2).lintegral_prod_right'
  have hg_lint : ∀ k : ℕ, ∫⁻ t in Set.Ioo (0 : ℝ) T, g_err k t =
      ENNReal.ofReal (‖U - U_seq (φ k)‖ ^ 2) := by
    intro k
    have h1 : ∫⁻ t in Set.Ioo (0 : ℝ) T, g_err k t =
        ∫⁻ tx, ‖(U - U_seq (φ k)) tx‖ₑ ^ (2 : ℝ) ∂(SpaceTimeMeasure T) := by
      exact (lintegral_prod (μ := volume.restrict (Set.Ioo (0 : ℝ) T)) (ν := (volume : Measure Space3))
        (fun tx : ℝ × Space3 => ‖(U - U_seq (φ k)) tx‖ₑ ^ (2 : ℝ))
        ((Lp.aestronglyMeasurable (U - U_seq (φ k))).enorm.pow_const 2)).symm
    rw [h1]
    simp_rw [enorm_rpow_two_eq_ofReal]
    rw [← ofReal_integral_eq_lintegral_ofReal ((Lp.memLp (U - U_seq (φ k))).norm.integrable_sq)
      (Eventually.of_forall fun _ => sq_nonneg _)]
    congr 1
    rw [norm_sq_spaceTimeL2_eq_iterated]
    exact integral_prod (μ := volume.restrict (Set.Ioo (0 : ℝ) T)) (ν := (volume : Measure Space3))
      (fun tx : ℝ × Space3 => ‖(U - U_seq (φ k)) tx‖ ^ 2)
      ((Lp.memLp (U - U_seq (φ k))).norm.integrable_sq)
  have htsum_lt_top : ∫⁻ t in Set.Ioo (0 : ℝ) T, (∑' k : ℕ, g_err k t) < ⊤ := by
    rw [lintegral_tsum hg_meas]
    calc ∑' k : ℕ, ∫⁻ t in Set.Ioo (0 : ℝ) T, g_err k t
        = ∑' k : ℕ, ENNReal.ofReal (‖U - U_seq (φ k)‖ ^ 2) := by simp_rw [hg_lint]
      _ ≤ ∑' k : ℕ, ((1 / 2 : ℝ≥0∞) ^ k) := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          have hle := ENNReal.ofReal_le_ofReal (hφ k)
          rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hle
          simpa [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)] using hle
      _ < ⊤ := by
          rw [ENNReal.tsum_geometric]
          have hlt : (1 - (1 / 2 : ℝ≥0∞))⁻¹ = 2 := by
            rw [show (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 by
              rw [ENNReal.sub_eq_of_eq_add (by simp)]
              exact (ENNReal.add_halves 1).symm]
            simp
          rw [hlt]
          exact ENNReal.ofNat_lt_top
  have hae_fin : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)), ∑' k : ℕ, g_err k t ≠ ⊤ :=
    (ae_lt_top' (AEMeasurable.tsum hg_meas) htsum_lt_top.ne).mono fun _ ht => ht.ne
  let U_rep : ℝ × Space3 → Space3 := (Lp.aestronglyMeasurable U).mk U
  have hU_rep_meas : StronglyMeasurable U_rep := (Lp.aestronglyMeasurable U).stronglyMeasurable_mk
  have hU_rep_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
      ∀ᵐ x : Space3, U (t, x) = U_rep (t, x) :=
    Measure.ae_ae_of_ae_prod (Lp.aestronglyMeasurable U).ae_eq_mk
  have hsub_all : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
      ∀ k : ℕ, ∀ᵐ x : Space3, (U - U_seq (φ k)) (t, x) = U (t, x) - U_seq (φ k) (t, x) :=
    ae_all_iff.mpr fun k => Measure.ae_ae_of_ae_prod (Lp.coeFn_sub U (U_seq (φ k)))
  have hsec_all : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
      ∀ k : ℕ, ∀ᵐ x : Space3, U_seq (φ k) (t, x) = ((projSum (φ k) t).1 : Space3 → Space3) x :=
    ae_all_iff.mpr fun k => hU_sec (φ k)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_fin, hU_rep_ae, hsub_all, hsec_all]
    with t ht hfin hrep hsub_t hsec_t
  have hg_tend : Tendsto (fun k => g_err k t) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin
  have hzero_x : ∫⁻ x : Space3, ‖U (t, x) - (u t).1 x‖ₑ ^ (2 : ℝ) = 0 := by
    have hle_k : ∀ k : ℕ,
        ∫⁻ x : Space3, ‖U (t, x) - (u t).1 x‖ₑ ^ (2 : ℝ) ≤
          4 * g_err k t + 4 * ENNReal.ofReal (‖u t - projSum (φ k) t‖ ^ 2) := by
      intro k
      have htri_x : ∀ᵐ x : Space3,
          ‖U (t, x) - (u t).1 x‖ₑ ^ (2 : ℝ) ≤
            4 * ‖(U - U_seq (φ k)) (t, x)‖ₑ ^ (2 : ℝ) +
            4 * ‖((u t - projSum (φ k) t).1 : Space3 → Space3) x‖ₑ ^ (2 : ℝ) := by
        filter_upwards [hsub_t k, hsec_t k, Lp.coeFn_sub (u t).1 (projSum (φ k) t).1]
          with x hx1 hx2 hx3
        have h2 : ((u t - projSum (φ k) t).1 : Space3 → Space3) x = (u t).1 x - (projSum (φ k) t).1 x := hx3
        have hsum_eq : U (t, x) - (u t).1 x =
            (U - U_seq (φ k)) (t, x) - ((u t - projSum (φ k) t).1 : Space3 → Space3) x := by
          rw [hx1, h2, hx2]; abel
        rw [hsum_eq, enorm_rpow_two_eq_ofReal, enorm_rpow_two_eq_ofReal, enorm_rpow_two_eq_ofReal]
        have hle_r : ‖(U - U_seq (φ k)) (t, x) - ((u t - projSum (φ k) t).1 : Space3 → Space3) x‖ ^ 2 ≤
            4 * ‖(U - U_seq (φ k)) (t, x)‖ ^ 2 +
            4 * ‖((u t - projSum (φ k) t).1 : Space3 → Space3) x‖ ^ 2 := by
          have ht1 := norm_sub_le ((U - U_seq (φ k)) (t, x))
            (((u t - projSum (φ k) t).1 : Space3 → Space3) x)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) ht1 2
          nlinarith [sq_nonneg (‖(U - U_seq (φ k)) (t, x)‖ -
            ‖((u t - projSum (φ k) t).1 : Space3 → Space3) x‖)]
        have hcast := ENNReal.ofReal_le_ofReal hle_r
        have hnn1 : 0 ≤ 4 * ‖(U - U_seq (φ k)) (t, x)‖ ^ 2 := by positivity
        have hnn2 : 0 ≤ 4 * ‖((u t - projSum (φ k) t).1 : Space3 → Space3) x‖ ^ 2 := by positivity
        rw [ENNReal.ofReal_add hnn1 hnn2,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
          ENNReal.ofReal_ofNat] at hcast
        exact hcast
      have htail_lint : ∫⁻ x : Space3, ‖((u t - projSum (φ k) t).1 : Space3 → Space3) x‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (‖u t - projSum (φ k) t‖ ^ 2) := by
        simp_rw [enorm_rpow_two_eq_ofReal]
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_energySpace (u t - projSum (φ k) t))
          (Eventually.of_forall fun _ => sq_nonneg _), integral_norm_sq_eq_norm_sq]
        rfl
      have hm2 : AEMeasurable (fun x : Space3 =>
          4 * ‖((u t - projSum (φ k) t).1 : Space3 → Space3) x‖ₑ ^ (2 : ℝ)) volume :=
        ((Lp.aestronglyMeasurable (u t - projSum (φ k) t).1).enorm.pow_const 2).const_mul 4
      calc ∫⁻ x : Space3, ‖U (t, x) - (u t).1 x‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ x : Space3, (4 * ‖(U - U_seq (φ k)) (t, x)‖ₑ ^ (2 : ℝ) +
              4 * ‖((u t - projSum (φ k) t).1 : Space3 → Space3) x‖ₑ ^ (2 : ℝ)) :=
            lintegral_mono_ae htri_x
        _ = 4 * g_err k t +
            4 * (∫⁻ x : Space3, ‖((u t - projSum (φ k) t).1 : Space3 → Space3) x‖ₑ ^ (2 : ℝ)) := by
              rw [lintegral_add_right' _ hm2, lintegral_const_mul' _ _ (by simp),
                lintegral_const_mul' _ _ (by simp)]
        _ = 4 * g_err k t + 4 * ENNReal.ofReal (‖u t - projSum (φ k) t‖ ^ 2) := by rw [htail_lint]
    have hφ_tend : Tendsto φ atTop atTop := tendsto_atTop_mono hφ_ge tendsto_id
    have htail_k : Tendsto (fun k => ENNReal.ofReal (‖u t - projSum (φ k) t‖ ^ 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k => ENNReal.ofReal (‖u t - projSum (φ k) t‖ ^ 2)) atTop
          (𝓝 (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp ((htail_tend t ht).comp hφ_tend)
      rwa [ENNReal.ofReal_zero] at h0
    have hrhs_tend : Tendsto (fun k => 4 * g_err k t + 4 * ENNReal.ofReal (‖u t - projSum (φ k) t‖ ^ 2))
        atTop (𝓝 0) := by
      have h1 := ENNReal.Tendsto.const_mul hg_tend (Or.inr (by simp : (4 : ℝ≥0∞) ≠ ⊤))
      have h2 := ENNReal.Tendsto.const_mul htail_k (Or.inr (by simp : (4 : ℝ≥0∞) ≠ ⊤))
      simpa only [mul_zero, add_zero] using h1.add h2
    exact le_antisymm (ge_of_tendsto hrhs_tend (Eventually.of_forall hle_k)) bot_le
  have hmeas_x : AEMeasurable (fun x : Space3 => ‖U (t, x) - (u t).1 x‖ₑ ^ (2 : ℝ)) volume := by
    have hU_t_meas : AEStronglyMeasurable (fun x : Space3 => U (t, x)) volume :=
      (hU_rep_meas.comp_measurable measurable_prodMk_left).aestronglyMeasurable.congr
        (hrep.mono fun _ hx => hx.symm)
    exact (hU_t_meas.sub (Lp.aestronglyMeasurable (u t).1)).enorm.pow_const 2
  have hae_x := (lintegral_eq_zero_iff' hmeas_x).mp hzero_x
  filter_upwards [hae_x] with x hx
  have h0 : ‖U (t, x) - (u t).1 x‖ₑ = 0 := by
    by_contra hne
    have hpos : (0 : ℝ≥0∞) < ‖U (t, x) - (u t).1 x‖ₑ := pos_iff_ne_zero.mpr hne
    have : (0 : ℝ≥0∞) < ‖U (t, x) - (u t).1 x‖ₑ ^ (2 : ℝ) := ENNReal.rpow_pos_of_nonneg hpos (by norm_num)
    exact this.ne' hx
  exact sub_eq_zero.mp (enorm_eq_zero.mp h0)

/-- Every weakly continuous, locally `H`-bounded flow `u : ℝ → EnergySpace` embeds into
`SpaceTimeL2 T` with iterated a.e. section equality `∀ᵐ t ∈ (0, T), ∀ᵐ x, U (t, x) = (u t).1 x`. -/
theorem embed_solution_into_spaceTimeL2 {T : ℝ} (_hT : 0 < T) (u : ℝ → EnergySpace)
    (hweak : ∀ φ : EnergySpace, ContinuousOn (fun t : ℝ => inner ℝ (u t) φ) (Set.Ioi 0))
    (hbd : ∃ M : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, ‖u t‖ ≤ M) :
    ∃ U : SpaceTimeL2 T,
      ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
        ∀ᵐ x : Space3, U (t, x) = (u t).1 x := by
  classical
  rcases hbd with ⟨M0, hM0⟩
  let M : ℝ := max M0 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM : ∀ t ∈ Set.Ioo (0 : ℝ) T, ‖u t‖ ≤ M := fun t ht => (hM0 t ht).trans (le_max_left _ _)
  let K : Submodule ℝ EnergySpace := trajSubmodule u T
  have hK_closed : IsClosed (K : Set EnergySpace) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have : SeparableSpace K := separableSpace_trajSubmodule u T
  obtain ⟨w, b, hb_eq⟩ := exists_hilbertBasis ℝ K
  have hw_count : w.Countable := countable_of_orthonormal (by
    have h1 := b.orthonormal
    rwa [hb_eq] at h1)
  have : Countable w := hw_count.to_subtype
  by_cases hw_emp : IsEmpty w
  · refine ⟨0, ?_⟩
    have h0_st : ((0 : SpaceTimeL2 T) : ℝ × Space3 → Space3) =ᵐ[SpaceTimeMeasure T] 0 :=
      Lp.coeFn_zero Space3 2 (SpaceTimeMeasure T)
    have h0_it : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
        ∀ᵐ x : Space3, ((0 : SpaceTimeL2 T) : ℝ × Space3 → Space3) (t, x) = 0 :=
      Measure.ae_ae_of_ae_prod h0_st
    filter_upwards [ae_restrict_mem measurableSet_Ioo, h0_it] with t ht h0t
    have hutK : u t ∈ K := mem_trajSubmodule_of_weakContinuous hweak ht
    have hsum0 : HasSum (fun i : w => b.repr ⟨u t, hutK⟩ i • b i) ⟨u t, hutK⟩ :=
      b.hasSum_repr ⟨u t, hutK⟩
    have hzeroK : (⟨u t, hutK⟩ : K) = 0 := by
      have hhas0 : HasSum (fun i : w => b.repr ⟨u t, hutK⟩ i • b i) 0 := hasSum_empty
      exact hsum0.unique hhas0
    have hut0 : u t = 0 := congrArg Subtype.val hzeroK
    rw [hut0]
    filter_upwards [h0t, Lp.coeFn_zero Space3 2 (volume : Measure Space3)] with x hx1 hx2
    change ((0 : SpaceTimeL2 T) : ℝ × Space3 → Space3) (t, x) = ((0 : L2Field) : Space3 → Space3) x
    rw [hx1, hx2]; rfl
  · have : Nonempty w := not_isEmpty_iff.mp hw_emp
    obtain ⟨enum, henum_surj⟩ := exists_surjective_nat w
    let S : ℕ → Finset w := fun N => (Finset.range N).image enum
    have hS_mono : Monotone S := fun a b hab => Finset.image_subset_image (Finset.range_mono hab)
    have hS_cover : ∀ i : w, ∃ N : ℕ, i ∈ S N := by
      intro i
      obtain ⟨n, rfl⟩ := henum_surj i
      exact ⟨n + 1, Finset.mem_image_of_mem enum (Finset.mem_range.mpr (Nat.lt_succ_self n))⟩
    -- Orthonormality of the embedded basis vectors in `EnergySpace`
    have hb_ortho : Orthonormal ℝ (fun i : w => ((b i : K) : EnergySpace)) := by
      refine ⟨fun i => b.orthonormal.1 i, fun i j hij => b.orthonormal.2 hij⟩
    let coeff : w → ℝ → ℝ := fun i t => inner ℝ (u t) ((b i : K) : EnergySpace)
    have hcoeff_cont : ∀ i : w, ContinuousOn (coeff i) (Set.Ioo (0 : ℝ) T) := fun i =>
      (hweak ((b i : K) : EnergySpace)).mono (fun s hs => hs.1)
    have hcoeff_bd : ∀ i : w, ∀ t ∈ Set.Ioo (0 : ℝ) T, |coeff i t| ≤ M := by
      intro i t ht
      calc |coeff i t| ≤ ‖u t‖ * ‖((b i : K) : EnergySpace)‖ := abs_real_inner_le_norm _ _
        _ = ‖u t‖ * 1 := by rw [hb_ortho.1 i]
        _ = ‖u t‖ := mul_one _
        _ ≤ M := hM t ht
    -- Each rank-1 space-time term `coeff i t • (b i).1.1 x` belongs to `SpaceTimeL2 T`
    let term : w → ℝ × Space3 → Space3 := fun i tx =>
      coeff i tx.1 • (((b i : K) : EnergySpace).1 : Space3 → Space3) tx.2
    have hterm_memLp : ∀ i : w, MemLp (term i) 2 (SpaceTimeMeasure T) := by
      intro i
      have hmeas_t : AEStronglyMeasurable (fun tx : ℝ × Space3 => coeff i tx.1)
          (SpaceTimeMeasure T) := by
        have hm1 : AEStronglyMeasurable (coeff i) (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
          (hcoeff_cont i).aestronglyMeasurable measurableSet_Ioo
        exact hm1.comp_fst
      have hmeas_x : AEStronglyMeasurable
          (fun tx : ℝ × Space3 => (((b i : K) : EnergySpace).1 : Space3 → Space3) tx.2)
          (SpaceTimeMeasure T) :=
        (Lp.aestronglyMeasurable (((b i : K) : EnergySpace).1)).comp_snd
      rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
      · simp only [ENNReal.toReal_ofNat]
        have heq : ∫⁻ tx, ‖term i tx‖ₑ ^ (2 : ℝ) ∂(SpaceTimeMeasure T) =
            ∫⁻ t in Set.Ioo (0 : ℝ) T, ∫⁻ x : Space3,
              ‖coeff i t‖ₑ ^ (2 : ℝ) * ‖(((b i : K) : EnergySpace).1 : Space3 → Space3) x‖ₑ ^ (2 : ℝ) := by
          rw [SpaceTimeMeasure, lintegral_prod]
          · refine lintegral_congr fun t => lintegral_congr fun x => ?_
            simp only [term, enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
          · exact (hmeas_t.smul hmeas_x).enorm.pow_const 2
        rw [heq]
        have hlin_x : ∫⁻ x : Space3, ‖(((b i : K) : EnergySpace).1 : Space3 → Space3) x‖ₑ ^ (2 : ℝ) = 1 := by
          simp_rw [enorm_rpow_two_eq_ofReal]
          rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_energySpace ((b i : K) : EnergySpace))
            (Eventually.of_forall fun _ => sq_nonneg _), integral_norm_sq_eq_norm_sq]
          have hnorm1 : ‖(((b i : K) : EnergySpace).1 : L2Field)‖ = 1 := hb_ortho.1 i
          rw [hnorm1, one_pow, ENNReal.ofReal_one]
        have hpull : ∀ t : ℝ,
            ∫⁻ x : Space3, ‖coeff i t‖ₑ ^ (2 : ℝ) *
                ‖(((b i : K) : EnergySpace).1 : Space3 → Space3) x‖ₑ ^ (2 : ℝ) =
              ‖coeff i t‖ₑ ^ (2 : ℝ) := by
          intro t
          rw [lintegral_const_mul'' _ ((Lp.aestronglyMeasurable _).enorm.pow_const 2),
            hlin_x, mul_one]
        simp_rw [hpull]
        have hle_M : ∫⁻ t in Set.Ioo (0 : ℝ) T, ‖coeff i t‖ₑ ^ (2 : ℝ) ≤
            ∫⁻ _t in Set.Ioo (0 : ℝ) T, (ENNReal.ofReal M) ^ (2 : ℝ) := by
          refine setLIntegral_mono_ae aemeasurable_const (Eventually.of_forall fun t ht => ?_)
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hcoeff_bd i t ht)
        calc ∫⁻ t in Set.Ioo (0 : ℝ) T, ‖coeff i t‖ₑ ^ (2 : ℝ)
            ≤ ∫⁻ _t in Set.Ioo (0 : ℝ) T, (ENNReal.ofReal M) ^ (2 : ℝ) := hle_M
          _ = (ENNReal.ofReal M) ^ (2 : ℝ) * volume (Set.Ioo (0 : ℝ) T) := by simp
          _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
              (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      · exact hmeas_t.smul hmeas_x
    let T_lp : w → SpaceTimeL2 T := fun i => (hterm_memLp i).toLp (term i)
    let U_seq : ℕ → SpaceTimeL2 T := fun N => ∑ i ∈ S N, T_lp i
    -- Partial-sum section equality: for a.e. `t ∈ (0, T)`, `U_seq N (t, ·) =ᵐ ∑_{i ∈ S N} coeff i t • (b i).1.1`
    have hU_sec : ∀ N : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
        ∀ᵐ x : Space3, U_seq N (t, x) =
          ((∑ i ∈ S N, coeff i t • ((b i : K) : EnergySpace)).1 : Space3 → Space3) x := by
      intro N
      have hsum_st : (U_seq N : ℝ × Space3 → Space3) =ᵐ[SpaceTimeMeasure T]
          fun tx => ∑ i ∈ S N, term i tx := by
        have h1 := lp_coeFn_finset_sum (S N) T_lp
        have h2 : ∀ i ∈ S N, (T_lp i : ℝ × Space3 → Space3) =ᵐ[SpaceTimeMeasure T] term i :=
          fun i _ => (hterm_memLp i).coeFn_toLp
        filter_upwards [h1, ae_ball_iff (Finset.countable_toSet (S N)) |>.mpr h2] with tx htx1 htx2
        rw [htx1]
        exact Finset.sum_congr rfl fun i hi => htx2 i hi
      have hsum_it := Measure.ae_ae_of_ae_prod hsum_st
      filter_upwards [hsum_it] with t ht
      have hfin_x : ((∑ i ∈ S N, coeff i t • ((b i : K) : EnergySpace)).1 : Space3 → Space3) =ᵐ[volume]
          fun x => ∑ i ∈ S N, coeff i t • (((b i : K) : EnergySpace).1 : Space3 → Space3) x := by
        have hcoe_sum : (∑ i ∈ S N, coeff i t • ((b i : K) : EnergySpace)).1 =
            ∑ i ∈ S N, coeff i t • ((b i : K) : EnergySpace).1 := by
          simp
        rw [hcoe_sum]
        have h1 := lp_coeFn_finset_sum (S N) (fun i => coeff i t • ((b i : K) : EnergySpace).1)
        have h2 : ∀ i ∈ S N, ((coeff i t • ((b i : K) : EnergySpace).1 : L2Field) : Space3 → Space3) =ᵐ[volume]
            fun x => coeff i t • (((b i : K) : EnergySpace).1 : Space3 → Space3) x :=
          fun i _ => Lp.coeFn_smul (coeff i t) ((b i : K) : EnergySpace).1
        filter_upwards [h1, ae_ball_iff (Finset.countable_toSet (S N)) |>.mpr h2] with x hx1 hx2
        rw [hx1]
        exact Finset.sum_congr rfl fun i hi => hx2 i hi
      filter_upwards [ht, hfin_x] with x hx1 hx2
      rw [hx1, hx2]
    -- Parseval tail `tail N t := ‖u t - ∑_{i ∈ S N} coeff i t • (b i).1‖²`
    let projSum : ℕ → ℝ → EnergySpace := fun N t =>
      ∑ i ∈ S N, coeff i t • ((b i : K) : EnergySpace)
    let tail : ℕ → ℝ → ℝ := fun N t => ‖u t - projSum N t‖ ^ 2
    have htail_eq : ∀ N : ℕ, ∀ t : ℝ,
        tail N t = ‖u t‖ ^ 2 - ∑ i ∈ S N, (coeff i t) ^ 2 := fun N t =>
      norm_sq_sub_orthonormal_sum hb_ortho (S N) (u t)
    have htail_nonneg : ∀ N t, 0 ≤ tail N t := fun N t => sq_nonneg _
    have htail_le : ∀ N : ℕ, ∀ t ∈ Set.Ioo (0 : ℝ) T, tail N t ≤ M ^ 2 := by
      intro N t ht
      rw [htail_eq N t]
      have hsum_nn : 0 ≤ ∑ i ∈ S N, (coeff i t) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hu_le : ‖u t‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM t ht) 2
      linarith
    have htail_tendsto : ∀ t ∈ Set.Ioo (0 : ℝ) T, Tendsto (fun N => tail N t) atTop (𝓝 0) := by
      intro t ht
      have hutK : u t ∈ K := mem_trajSubmodule_of_weakContinuous hweak ht
      have hhas : HasSum (fun i : w => b.repr ⟨u t, hutK⟩ i • b i) ⟨u t, hutK⟩ :=
        b.hasSum_repr ⟨u t, hutK⟩
      -- Map through continuous inclusion `K → EnergySpace`
      have hhasE : HasSum (fun i : w => coeff i t • ((b i : K) : EnergySpace)) (u t) := by
        have hcomp : HasSum (fun i : w => ((b.repr ⟨u t, hutK⟩ i • b i : K) : EnergySpace))
            ((⟨u t, hutK⟩ : K) : EnergySpace) :=
          hhas.map (K.subtype.toAddMonoidHom) continuous_subtype_val
        refine hcomp.congr_fun fun i => ?_
        have hr : b.repr ⟨u t, hutK⟩ i = coeff i t := by
          rw [b.repr_apply_apply ⟨u t, hutK⟩ i, real_inner_comm]
          rfl
        simp [hr]
      have hS_tend : Tendsto S atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro s
        choose N hN using fun i : s => hS_cover i.1
        refine ⟨Finset.univ.sup N, fun m hm => ?_⟩
        intro i hi
        have hle : N ⟨i, hi⟩ ≤ m := (Finset.le_sup (Finset.mem_univ ⟨i, hi⟩)).trans hm
        exact hS_mono hle (hN ⟨i, hi⟩)
      have hproj_tend : Tendsto (fun N => projSum N t) atTop (𝓝 (u t)) :=
        hhasE.comp hS_tend
      have hsub_tend : Tendsto (fun N => u t - projSum N t) atTop (𝓝 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := u t)).sub hproj_tend
      have hnorm_tend : Tendsto (fun N => ‖u t - projSum N t‖ ^ 2) atTop (𝓝 0) := by
        simpa using (hsub_tend.norm).pow 2
      exact hnorm_tend
    -- Measurability of `t ↦ ‖u t‖²` on `(0, T)` as the pointwise limit of `∑_{i ∈ S N} (coeff i t)²`
    have hnorm_meas : AEStronglyMeasurable (fun t : ℝ => ‖u t‖ ^ 2)
        (volume.restrict (Set.Ioo (0 : ℝ) T)) := by
      have hpart_meas : ∀ N : ℕ, AEStronglyMeasurable (fun t : ℝ => ∑ i ∈ S N, (coeff i t) ^ 2)
          (volume.restrict (Set.Ioo (0 : ℝ) T)) := by
        intro N
        have hcont : ContinuousOn (fun t : ℝ => ∑ i ∈ S N, (coeff i t) ^ 2) (Set.Ioo (0 : ℝ) T) :=
          continuousOn_finsetSum _ fun i _ => (hcoeff_cont i).pow 2
        exact hcont.aestronglyMeasurable measurableSet_Ioo
      refine aestronglyMeasurable_of_tendsto_ae atTop hpart_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hrew : (fun N => ∑ i ∈ S N, (coeff i t) ^ 2) = fun N => ‖u t‖ ^ 2 - tail N t := by
        funext N
        linarith [htail_eq N t]
      rw [hrew]
      simpa using (tendsto_const_nhds (x := ‖u t‖ ^ 2)).sub (htail_tendsto t ht)
    have htail_meas : ∀ N : ℕ, AEStronglyMeasurable (tail N)
        (volume.restrict (Set.Ioo (0 : ℝ) T)) := by
      intro N
      have hpart : AEStronglyMeasurable (fun t : ℝ => ∑ i ∈ S N, (coeff i t) ^ 2)
          (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
        (continuousOn_finsetSum _ fun i _ => (hcoeff_cont i).pow 2).aestronglyMeasurable
          measurableSet_Ioo
      have heq : tail N = fun t => ‖u t‖ ^ 2 - ∑ i ∈ S N, (coeff i t) ^ 2 :=
        funext (htail_eq N)
      rw [heq]
      exact hnorm_meas.sub hpart
    have htail_int_tend : Tendsto (fun N => ∫ t in Set.Ioo (0 : ℝ) T, tail N t) atTop (𝓝 0) := by
      have hbound_int : Integrable (fun _ : ℝ => M ^ 2) (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
        integrable_const _
      have h := tendsto_integral_of_dominated_convergence (fun _ : ℝ => M ^ 2) htail_meas hbound_int
        (fun N => by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [Real.norm_of_nonneg (htail_nonneg N t)]
          exact htail_le N t ht)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact htail_tendsto t ht)
      simpa using h
    -- Cauchy bound: for `N ≤ N'`, `‖U_seq N' - U_seq N‖² ≤ ∫_0^T tail N t dt`
    have hdiff_le : ∀ {N N' : ℕ}, N ≤ N' →
        ‖U_seq N' - U_seq N‖ ^ 2 ≤ ∫ t in Set.Ioo (0 : ℝ) T, tail N t := by
      intro N N' hle
      rw [norm_sq_spaceTimeL2_eq_iterated]
      have hsub_ae := Measure.ae_ae_of_ae_prod (Lp.coeFn_sub (U_seq N') (U_seq N))
      have hint_congr : (fun t : ℝ => ∫ x : Space3, ‖(U_seq N' - U_seq N) (t, x)‖ ^ 2) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)]
          (fun t : ℝ => ∑ i ∈ S N' \ S N, (coeff i t) ^ 2) := by
        filter_upwards [hsub_ae, hU_sec N', hU_sec N] with t hsub hsec' hsec
        have hdiff_E : projSum N' t - projSum N t =
            ∑ i ∈ S N' \ S N, coeff i t • ((b i : K) : EnergySpace) := by
          dsimp [projSum]
          rw [← Finset.sum_sdiff (hS_mono hle)]
          abel
        have hcongr_x : (fun x : Space3 => ‖(U_seq N' - U_seq N) (t, x)‖ ^ 2) =ᵐ[volume]
            (fun x : Space3 => ‖((projSum N' t - projSum N t).1 : Space3 → Space3) x‖ ^ 2) := by
          filter_upwards [hsub, hsec', hsec, Lp.coeFn_sub (projSum N' t).1 (projSum N t).1]
            with x hx1 hx2 hx3 hx4
          have h1 : (U_seq N' - U_seq N) (t, x) = U_seq N' (t, x) - U_seq N (t, x) := hx1
          have h2 : ((projSum N' t - projSum N t).1 : Space3 → Space3) x =
              (projSum N' t).1 x - (projSum N t).1 x := hx4
          rw [h1, hx2, hx3, h2]
        rw [integral_congr_ae hcongr_x, integral_norm_sq_eq_norm_sq, hdiff_E]
        change ‖∑ i ∈ S N' \ S N, coeff i t • ((b i : K) : EnergySpace)‖ ^ 2 = _
        exact norm_sq_sum_smul_orthonormal hb_ortho (S N' \ S N) (fun i => coeff i t)
      rw [integral_congr_ae hint_congr]
      have hsdiff_int : Integrable (fun t : ℝ => ∑ i ∈ S N' \ S N, (coeff i t) ^ 2)
          (volume.restrict (Set.Ioo (0 : ℝ) T)) := by
        refine Integrable.of_bound
          ((continuousOn_finsetSum _ fun i _ => (hcoeff_cont i).pow 2).aestronglyMeasurable
            measurableSet_Ioo) (M ^ 2) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hsum_nn : 0 ≤ ∑ i ∈ S N' \ S N, (coeff i t) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [Real.norm_of_nonneg hsum_nn]
        have hle_tot : ∑ i ∈ S N' \ S N, (coeff i t) ^ 2 ≤ tail N t := by
          have hadd := Finset.sum_sdiff (f := fun i => (coeff i t) ^ 2) (hS_mono hle)
          have htail' := htail_nonneg N' t
          rw [htail_eq N' t] at htail'
          rw [htail_eq N t]
          linarith
        exact hle_tot.trans (htail_le N t ht)
      have htail_int : Integrable (tail N) (volume.restrict (Set.Ioo (0 : ℝ) T)) := by
        refine Integrable.of_bound (htail_meas N) (M ^ 2) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_of_nonneg (htail_nonneg N t)]
        exact htail_le N t ht
      refine integral_mono_ae hsdiff_int htail_int (Eventually.of_forall fun t => ?_)
      have hadd := Finset.sum_sdiff (f := fun i => (coeff i t) ^ 2) (hS_mono hle)
      have htail' := htail_nonneg N' t
      rw [htail_eq N' t] at htail'
      rw [htail_eq N t]
      linarith
    have hCauchy : CauchySeq U_seq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hev := htail_int_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (ε / 2) ^ 2))
      rw [Filter.eventually_atTop] at hev
      rcases hev with ⟨N0, hN0⟩
      refine ⟨N0, fun m hm n hn => ?_⟩
      have hbound : ∀ k ≥ N0, ‖U_seq k - U_seq N0‖ < ε / 2 := by
        intro k hk
        have hsq := (hdiff_le hk).trans_lt (hN0 N0 le_rfl)
        have hnn : 0 ≤ ‖U_seq k - U_seq N0‖ := norm_nonneg _
        nlinarith [sq_nonneg (‖U_seq k - U_seq N0‖ - ε / 2)]
      calc dist (U_seq m) (U_seq n)
          ≤ dist (U_seq m) (U_seq N0) + dist (U_seq N0) (U_seq n) := dist_triangle _ _ _
        _ = ‖U_seq m - U_seq N0‖ + ‖U_seq n - U_seq N0‖ := by
            rw [dist_eq_norm, dist_comm (U_seq N0), dist_eq_norm]
        _ < ε / 2 + ε / 2 := add_lt_add (hbound m hm) (hbound n hn)
        _ = ε := by ring
    obtain ⟨U, hU_lim⟩ := cauchySeq_tendsto_of_complete hCauchy
    exact ⟨U, ae_section_eq_of_approx_tendsto u projSum U_seq U hU_lim hU_sec htail_tendsto⟩

/-! ### Part 2: Pure Metric-Space Hausdorff Dimension Lower Bound via Holder Inverse -/

/-- The closed cube `[-1, 1]^m ⊂ (Fin m → ℝ)` has Hausdorff dimension `m`. -/
lemma dimH_cube_fin (m : ℕ) :
    dimH (Set.pi Set.univ fun _ : Fin m => Set.Icc (-1 : ℝ) 1) = (m : ℝ≥0∞) := by
  have h0 : (0 : Fin m → ℝ) ∈ interior (Set.pi Set.univ fun _ : Fin m => Set.Icc (-1 : ℝ) 1) := by
    rw [mem_interior]
    refine ⟨Metric.ball (0 : Fin m → ℝ) 1, ?_, Metric.isOpen_ball, Metric.mem_ball_self one_pos⟩
    intro x hx i _
    have hxi : dist (x i) 0 < 1 := (dist_le_pi_dist x 0 i).trans_lt (Metric.mem_ball.mp hx)
    rw [Real.dist_eq, sub_zero, abs_lt] at hxi
    exact ⟨hxi.1.le, hxi.2.le⟩
  rw [Real.dimH_of_nonempty_interior ⟨0, h0⟩]
  simp

/-- If `F : [-1, 1]^m → S ⊆ SpaceTimeL2 T` satisfies the reverse Holder lower bound
`dist b b' ≤ K * (dist (F b) (F b')) ^ α` with `K > 0, α > 0`, then `m * α ≤ dimH S`. -/
lemma dimH_ge_of_holder_lower_bound {T : ℝ} {m : ℕ} {α K : ℝ}
    (hα : 0 < α) (hK : 0 < K)
    {S : Set (SpaceTimeL2 T)}
    (F : (Fin m → Set.Icc (-1 : ℝ) 1) → SpaceTimeL2 T)
    (hmem : ∀ b, F b ∈ S)
    (hsep : ∀ b b' : Fin m → Set.Icc (-1 : ℝ) 1,
      dist (fun i => (b i).1) (fun i => (b' i).1) ≤ K * (dist (F b) (F b')) ^ α) :
    (m : ℝ≥0∞) * ENNReal.ofReal α ≤ dimH S := by
  classical
  let toCube : (Fin m → Set.Icc (-1 : ℝ) 1) → (Fin m → ℝ) := fun b i => (b i).1
  let cube : Set (Fin m → ℝ) := Set.pi Set.univ fun _ : Fin m => Set.Icc (-1 : ℝ) 1
  let invMap : SpaceTimeL2 T → (Fin m → ℝ) := fun U =>
    if h : ∃ b, F b = U then toCube h.choose else 0
  have hinv_apply : ∀ b, invMap (F b) = toCube b := by
    intro b
    have hex : ∃ b0, F b0 = F b := ⟨b, rfl⟩
    change (if h : ∃ b0, F b0 = F b then toCube h.choose else 0) = toCube b
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have h0 := hsep hex.choose b
    rw [hex.choose_spec, dist_self, Real.zero_rpow hα.ne', mul_zero] at h0
    exact dist_le_zero.mp h0
  have hcube_sub : cube ⊆ invMap '' (Set.range F) := by
    intro y hy
    let b : Fin m → Set.Icc (-1 : ℝ) 1 := fun i => ⟨y i, hy i (Set.mem_univ i)⟩
    refine ⟨F b, ⟨b, rfl⟩, hinv_apply b⟩
  let Knn : ℝ≥0 := ⟨K, hK.le⟩
  let αnn : ℝ≥0 := ⟨α, hα.le⟩
  have hαnn_pos : (0 : ℝ≥0) < αnn := by exact_mod_cast hα
  have hK_eq : ENNReal.ofReal K = (Knn : ℝ≥0∞) := by
    rw [ENNReal.ofReal]; congr 1; exact Real.toNNReal_of_nonneg hK.le
  have hholder : HolderOnWith Knn αnn invMap (Set.range F) := by
    rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩
    rw [hinv_apply b, hinv_apply b', edist_dist, edist_dist]
    have h1 := hsep b b'
    calc ENNReal.ofReal (dist (toCube b) (toCube b'))
        ≤ ENNReal.ofReal (K * (dist (F b) (F b')) ^ α) := ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal K * ENNReal.ofReal ((dist (F b) (F b')) ^ α) :=
          ENNReal.ofReal_mul hK.le
      _ = (Knn : ℝ≥0∞) * (ENNReal.ofReal (dist (F b) (F b'))) ^ (αnn : ℝ) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.le, hK_eq]
          rfl
  have hdim_le := hholder.dimH_image_le hαnn_pos
  have hrange_sub : Set.range F ⊆ S := by
    rintro _ ⟨b, rfl⟩
    exact hmem b
  have hchain : (m : ℝ≥0∞) ≤ dimH S / (αnn : ℝ≥0∞) := by
    calc (m : ℝ≥0∞) = dimH cube := (dimH_cube_fin m).symm
      _ ≤ dimH (invMap '' Set.range F) := dimH_mono hcube_sub
      _ ≤ dimH (Set.range F) / (αnn : ℝ≥0∞) := hdim_le
      _ ≤ dimH S / (αnn : ℝ≥0∞) := ENNReal.div_le_div_right (dimH_mono hrange_sub) _
  have hα_ne0 : (αnn : ℝ≥0∞) ≠ 0 := by exact_mod_cast hαnn_pos.ne'
  have hα_ne_top : (αnn : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hmul : (m : ℝ≥0∞) * (αnn : ℝ≥0∞) ≤ dimH S :=
    (ENNReal.le_div_iff_mul_le (Or.inl hα_ne0) (Or.inl hα_ne_top)).mp hchain
  have hcoe_eq : ENNReal.ofReal α = (αnn : ℝ≥0∞) := by
    rw [ENNReal.ofReal]
    congr 1
    exact Real.toNNReal_of_nonneg hα.le
  rwa [hcoe_eq]

end LaneA

end NavierStokesPrevalence
