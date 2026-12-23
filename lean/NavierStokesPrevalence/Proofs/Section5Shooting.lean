-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Analysis.Profile
public import NavierStokesPrevalence.Proofs.Section3Lyapunov
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff
open MeasureTheory Filter Topology

/-! ## Section 5 & Section 7: Finite-Dimensional Shooting Engine (`F = {0}` and `F ≠ {0}`, `K^m`) -/

/-- Type wrapper equipping `sp.F` with the expanding Lyapunov norm `|f|_* = sp.lyapNorm f`
as its `NormedAddCommGroup` / `NormedSpace ℝ` structure (for Brouwer no-retraction on `K^m`). -/
structure LyapVec {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a) where
  val : sp.F

namespace LyapVec

variable {c : CIJPProfileData} {a : ℝ} {sp : SpectralSplitAt c a}

instance : Zero (LyapVec sp) := ⟨⟨0⟩⟩
instance : Add (LyapVec sp) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (LyapVec sp) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (LyapVec sp) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul ℝ (LyapVec sp) := ⟨fun r x => ⟨r • x.val⟩⟩

@[ext] lemma ext {x y : LyapVec sp} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

lemma zero_val : (0 : LyapVec sp).val = 0 := rfl
lemma add_val (x y : LyapVec sp) : (x + y).val = x.val + y.val := rfl
lemma neg_val (x : LyapVec sp) : (-x).val = -x.val := rfl
lemma sub_val (x y : LyapVec sp) : (x - y).val = x.val - y.val := rfl
lemma smul_val (r : ℝ) (x : LyapVec sp) : (r • x).val = r • x.val := rfl

instance : AddCommGroup (LyapVec sp) where
  add_assoc x y z := ext (add_assoc x.val y.val z.val)
  zero_add x := ext (zero_add x.val)
  add_zero x := ext (add_zero x.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := ext (neg_add_cancel x.val)
  add_comm x y := ext (add_comm x.val y.val)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.val y.val)

instance : Module ℝ (LyapVec sp) where
  one_smul x := ext (one_smul ℝ x.val)
  mul_smul r s x := ext (mul_smul r s x.val)
  smul_zero r := ext (smul_zero r)
  smul_add r x y := ext (smul_add r x.val y.val)
  add_smul r s x := ext (add_smul r s x.val)
  zero_smul x := ext (zero_smul ℝ x.val)

/-- Linear equivalence between `LyapVec sp` and `sp.F`. -/
def toFLinearEquiv : LyapVec sp ≃ₗ[ℝ] sp.F where
  toFun := LyapVec.val
  invFun := LyapVec.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma lyapNorm_zero : sp.lyapNorm 0 = 0 := by
  unfold SpectralSplitAt.lyapNorm SpectralSplitAt.lyapNormSq
  simp

lemma lyapNorm_eq_zero_iff (f : sp.F) : sp.lyapNorm f = 0 ↔ f = 0 := by
  constructor
  · intro h
    rcases lyapNorm_equiv sp with ⟨c1, _, hc1, _, heq⟩
    have hle := (heq f).1
    rw [h] at hle
    have h0 : ‖f‖ ≤ 0 := by nlinarith [norm_nonneg f]
    exact norm_le_zero_iff.mp h0
  · rintro rfl; exact lyapNorm_zero

lemma lyapNorm_smul (r : ℝ) (f : sp.F) : sp.lyapNorm (r • f) = |r| * sp.lyapNorm f := by
  unfold SpectralSplitAt.lyapNorm SpectralSplitAt.lyapNormSq
  have hfn : ∀ t : ℝ,
      ‖NormedSpace.exp ((-t) • sp.A) (r • f)‖ ^ 2 =
        r ^ 2 * ‖NormedSpace.exp ((-t) • sp.A) f‖ ^ 2 := by
    intro t
    rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hfn, integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

lemma lyapNorm_add_le (f g : sp.F) : sp.lyapNorm (f + g) ≤ sp.lyapNorm f + sp.lyapNorm g := by
  have hsq : sp.lyapNormSq (f + g) ≤ (sp.lyapNorm f + sp.lyapNorm g) ^ 2 := by
    have hfn : ∀ t : ℝ,
        ‖NormedSpace.exp ((-t) • sp.A) (f + g)‖ ^ 2 =
          ‖NormedSpace.exp ((-t) • sp.A) f‖ ^ 2 +
            2 * inner ℝ (NormedSpace.exp ((-t) • sp.A) f) (NormedSpace.exp ((-t) • sp.A) g) +
            ‖NormedSpace.exp ((-t) • sp.A) g‖ ^ 2 := by
      intro t
      rw [map_add, norm_add_sq_real]
    have hsq_eq : sp.lyapNormSq (f + g) =
        sp.lyapNormSq f + 2 * sp.lyapInner f g + sp.lyapNormSq g := by
      unfold SpectralSplitAt.lyapNormSq SpectralSplitAt.lyapInner
      simp_rw [hfn]
      have hf_int : IntegrableOn (fun r : ℝ => ‖NormedSpace.exp ((-r) • sp.A) f‖ ^ 2) (Set.Ioi 0) := by
        simpa [real_inner_self_eq_norm_sq] using integrableOn_lyap_integrand_pub sp f f
      have hg_int : IntegrableOn (fun r : ℝ => ‖NormedSpace.exp ((-r) • sp.A) g‖ ^ 2) (Set.Ioi 0) := by
        simpa [real_inner_self_eq_norm_sq] using integrableOn_lyap_integrand_pub sp g g
      have hfg_int := integrableOn_lyap_integrand_pub sp f g
      have h12_int : IntegrableOn (fun r : ℝ =>
          ‖NormedSpace.exp ((-r) • sp.A) f‖ ^ 2 +
            2 * inner ℝ (NormedSpace.exp ((-r) • sp.A) f) (NormedSpace.exp ((-r) • sp.A) g))
          (Set.Ioi 0) := hf_int.add (hfg_int.const_mul 2)
      rw [integral_add h12_int hg_int, integral_add hf_int (hfg_int.const_mul 2), integral_const_mul]
    rw [hsq_eq]
    have hcs := le_trans (le_abs_self _) (abs_lyapInner_le sp f g)
    have hf2 : sp.lyapNorm f ^ 2 = sp.lyapNormSq f := Real.sq_sqrt (lyapNormSq_nonneg sp f)
    have hg2 : sp.lyapNorm g ^ 2 = sp.lyapNormSq g := Real.sq_sqrt (lyapNormSq_nonneg sp g)
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  have hnn : 0 ≤ sp.lyapNorm f + sp.lyapNorm g :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sqrt_sq hnn] at hsqrt
  exact hsqrt

noncomputable def lyapAddGroupNorm (sp : SpectralSplitAt c a) : AddGroupNorm (LyapVec sp) where
  toFun x := sp.lyapNorm x.val
  map_zero' := lyapNorm_zero
  add_le' x y := lyapNorm_add_le x.val y.val
  neg' x := by
    change sp.lyapNorm (-x.val) = sp.lyapNorm x.val
    have h : -x.val = (-1 : ℝ) • x.val := by simp
    rw [h, lyapNorm_smul]
    simp
  eq_zero_of_map_eq_zero' x hx := ext ((lyapNorm_eq_zero_iff x.val).mp hx)

noncomputable instance : NormedAddCommGroup (LyapVec sp) :=
  (lyapAddGroupNorm sp).toNormedAddCommGroup

lemma norm_eq_lyapNorm (x : LyapVec sp) : ‖x‖ = sp.lyapNorm x.val := rfl

noncomputable instance : NormedSpace ℝ (LyapVec sp) where
  norm_smul_le r x := by
    rw [norm_eq_lyapNorm, norm_eq_lyapNorm, smul_val, lyapNorm_smul, Real.norm_eq_abs]

instance : FiniteDimensional ℝ (LyapVec sp) :=
  Module.Finite.equiv LyapVec.toFLinearEquiv.symm

lemma continuous_mk : Continuous (LyapVec.mk (sp := sp)) := by
  rcases lyapNorm_equiv sp with ⟨_, c2, _, hc2, heq⟩
  refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε / c2, div_pos hε hc2, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy ⊢
  change sp.lyapNorm (y - x) < ε
  calc sp.lyapNorm (y - x) ≤ c2 * ‖y - x‖ := (heq (y - x)).2
    _ < c2 * (ε / c2) := mul_lt_mul_of_pos_left hy hc2
    _ = ε := mul_div_cancel₀ ε hc2.ne'

lemma continuous_val : Continuous (LyapVec.val (sp := sp)) := by
  rcases lyapNorm_equiv sp with ⟨c1, _, hc1, _, heq⟩
  refine Metric.continuous_iff.mpr fun x ε hε => ⟨c1 * ε, mul_pos hc1 hε, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy ⊢
  change sp.lyapNorm (y.val - x.val) < c1 * ε at hy
  have hle := (heq (y.val - x.val)).1
  nlinarith

end LyapVec

/-! ## Strict Outward Derivative Lemma for `t ↦ |c(t)|_*²` -/

lemma lyapNormSq_hasDerivWithinAt
    {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    {γ : ℝ → sp.F} {v : sp.F} {s : Set ℝ} {t0 : ℝ}
    (hγ : HasDerivWithinAt γ v s t0) :
    HasDerivWithinAt (fun t => sp.lyapNormSq (γ t)) (2 * sp.lyapInner (γ t0) v) s t0 := by
  rcases lyapNorm_equiv sp with ⟨_, c2, _, hc2, heq⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hdiff : ∀ t : ℝ, t ≠ t0 →
      slope (fun q => sp.lyapNormSq (γ q)) t0 t =
        2 * sp.lyapInner (γ t0) (slope γ t0 t) +
          (t - t0) * sp.lyapNormSq (slope γ t0 t) := by
    intro t ht
    have hsub : t - t0 ≠ 0 := sub_ne_zero.mpr ht
    have hγt : γ t = γ t0 + (t - t0) • slope γ t0 t := by
      simp [slope_def_module, smul_smul, mul_inv_cancel₀ hsub]
    have hexp : sp.lyapNormSq (γ t0 + (t - t0) • slope γ t0 t) =
        sp.lyapNormSq (γ t0) + 2 * (t - t0) * sp.lyapInner (γ t0) (slope γ t0 t) +
          (t - t0) ^ 2 * sp.lyapNormSq (slope γ t0 t) := by
      unfold SpectralSplitAt.lyapNormSq SpectralSplitAt.lyapInner
      have hfn : ∀ r : ℝ,
          ‖NormedSpace.exp ((-r) • sp.A) (γ t0 + (t - t0) • slope γ t0 t)‖ ^ 2 =
            ‖NormedSpace.exp ((-r) • sp.A) (γ t0)‖ ^ 2 +
              (2 * (t - t0)) * inner ℝ (NormedSpace.exp ((-r) • sp.A) (γ t0))
                (NormedSpace.exp ((-r) • sp.A) (slope γ t0 t)) +
              (t - t0) ^ 2 * ‖NormedSpace.exp ((-r) • sp.A) (slope γ t0 t)‖ ^ 2 := by
        intro r
        rw [map_add, map_smul, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right]
        ring
      simp_rw [hfn]
      have h1 : IntegrableOn (fun r : ℝ => ‖NormedSpace.exp ((-r) • sp.A) (γ t0)‖ ^ 2) (Set.Ioi 0) := by
        simpa [real_inner_self_eq_norm_sq] using integrableOn_lyap_integrand_pub sp (γ t0) (γ t0)
      have h2 : IntegrableOn (fun r : ℝ => ‖NormedSpace.exp ((-r) • sp.A) (slope γ t0 t)‖ ^ 2) (Set.Ioi 0) := by
        simpa [real_inner_self_eq_norm_sq] using
          integrableOn_lyap_integrand_pub sp (slope γ t0 t) (slope γ t0 t)
      have h12 := integrableOn_lyap_integrand_pub sp (γ t0) (slope γ t0 t)
      have h12_int : IntegrableOn (fun r : ℝ =>
          ‖NormedSpace.exp ((-r) • sp.A) (γ t0)‖ ^ 2 +
            2 * (t - t0) * inner ℝ (NormedSpace.exp ((-r) • sp.A) (γ t0))
              (NormedSpace.exp ((-r) • sp.A) (slope γ t0 t)))
          (Set.Ioi 0) := h1.add (h12.const_mul (2 * (t - t0)))
      rw [integral_add h12_int (h2.const_mul ((t - t0) ^ 2)),
        integral_add h1 (h12.const_mul (2 * (t - t0))),
        integral_const_mul, integral_const_mul]
    rw [slope_def_field, hγt, hexp]
    field_simp [hsub]
    ring
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hγ
  have hterm1 : Filter.Tendsto (fun t => 2 * sp.lyapInner (γ t0) (slope γ t0 t))
      (nhdsWithin t0 (s \ {t0})) (nhds (2 * sp.lyapInner (γ t0) v)) := by
    have hlyap_nn : 0 ≤ sp.lyapNorm (γ t0) := Real.sqrt_nonneg _
    have hcont : Continuous (fun w : sp.F => 2 * sp.lyapInner (γ t0) w) := by
      have hden_pos : 0 < 2 * (sp.lyapNorm (γ t0) + 1) * c2 := by positivity
      refine Metric.continuous_iff.mpr fun w ε hε =>
        ⟨ε / (2 * (sp.lyapNorm (γ t0) + 1) * c2), div_pos hε hden_pos, fun w' hw' => ?_⟩
      rw [dist_eq_norm] at hw' ⊢
      have hlin : sp.lyapInner (γ t0) w' - sp.lyapInner (γ t0) w = sp.lyapInner (γ t0) (w' - w) := by
        unfold SpectralSplitAt.lyapInner
        rw [← integral_sub (integrableOn_lyap_integrand_pub sp (γ t0) w')
          (integrableOn_lyap_integrand_pub sp (γ t0) w)]
        congr 1; ext r; rw [map_sub, inner_sub_right]
      have hmul : ‖2 * sp.lyapInner (γ t0) w' - 2 * sp.lyapInner (γ t0) w‖ =
          2 * |sp.lyapInner (γ t0) (w' - w)| := by
        rw [← mul_sub, hlin, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hmul]
      have hcs := abs_lyapInner_le sp (γ t0) (w' - w)
      have hle := (heq (w' - w)).2
      have hww_nn : 0 ≤ sp.lyapNorm (w' - w) := Real.sqrt_nonneg _
      have hstep1 : sp.lyapNorm (γ t0) * sp.lyapNorm (w' - w) ≤
          (sp.lyapNorm (γ t0) + 1) * (c2 * ‖w' - w‖) :=
        mul_le_mul (by linarith) hle hww_nn (by linarith)
      have h1 : sp.lyapNorm (γ t0) + 1 ≠ 0 := by linarith
      calc 2 * |sp.lyapInner (γ t0) (w' - w)|
          ≤ 2 * (sp.lyapNorm (γ t0) * sp.lyapNorm (w' - w)) := by linarith
        _ ≤ 2 * ((sp.lyapNorm (γ t0) + 1) * (c2 * ‖w' - w‖)) := by linarith
        _ < 2 * ((sp.lyapNorm (γ t0) + 1) * (c2 * (ε / (2 * (sp.lyapNorm (γ t0) + 1) * c2)))) := by
            nlinarith
        _ = ε := by field_simp [h1, hc2.ne']
    exact (hcont.tendsto v).comp hslope
  have hterm2 : Filter.Tendsto (fun t => (t - t0) * sp.lyapNormSq (slope γ t0 t))
      (nhdsWithin t0 (s \ {t0})) (nhds 0) := by
    have hsq_cont : Continuous (fun w : sp.F => sp.lyapNormSq w) := by
      have hfn : (fun w : sp.F => sp.lyapNormSq w) = fun w => (LyapVec.mk (sp := sp) w |> norm) ^ 2 := by
        ext w; change sp.lyapNormSq w = sp.lyapNorm w ^ 2
        exact (Real.sq_sqrt (lyapNormSq_nonneg sp w)).symm
      rw [hfn]
      exact (continuous_norm.comp LyapVec.continuous_mk).pow 2
    have h1 : Filter.Tendsto (fun t : ℝ => t - t0) (nhdsWithin t0 (s \ {t0})) (nhds 0) := by
      have hid : Filter.Tendsto (fun t : ℝ => t) (nhdsWithin t0 (s \ {t0})) (nhds t0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa [sub_self] using hid.sub (tendsto_const_nhds (x := t0))
    have h2 : Filter.Tendsto (fun t : ℝ => sp.lyapNormSq (slope γ t0 t))
        (nhdsWithin t0 (s \ {t0})) (nhds (sp.lyapNormSq v)) :=
      (hsq_cont.tendsto v).comp hslope
    simpa [zero_mul] using h1.mul h2
  have hsum : Filter.Tendsto
      (fun t => 2 * sp.lyapInner (γ t0) (slope γ t0 t) + (t - t0) * sp.lyapNormSq (slope γ t0 t))
      (nhdsWithin t0 (s \ {t0})) (nhds (2 * sp.lyapInner (γ t0) v)) := by
    simpa [add_zero] using hterm1.add hterm2
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hdiff t ht.2).symm

/-- If `f` has strictly positive right derivative at `t0 < T` on `[ε, T]` with `f t0 = 1`,
then for every `t1 ∈ (t0, T]` there exists `s ∈ (t0, t1)` with `1 < f s`. -/
lemma exists_gt_one_after_pos_deriv
    {f : ℝ → ℝ} {d ε T t0 t1 : ℝ}
    (hεt0 : ε ≤ t0) (ht0t1 : t0 < t1) (ht1T : t1 ≤ T)
    (hf0 : f t0 = 1) (hd : 0 < d)
    (hderiv : HasDerivWithinAt f d (Set.Icc ε T) t0) :
    ∃ s ∈ Set.Ioo t0 t1, 1 < f s := by
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hderiv
  have hmem : Set.Ioi (0 : ℝ) ∈ nhds d := Ioi_mem_nhds hd
  have hev := hslope.eventually hmem
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hball⟩
  let s := t0 + min (δ / 2) ((t1 - t0) / 2)
  have hs_gt : t0 < s := by
    dsimp [s]
    have : 0 < min (δ / 2) ((t1 - t0) / 2) := lt_min (by linarith) (by linarith)
    linarith
  have hs_lt : s < t1 := by
    dsimp [s]
    have : min (δ / 2) ((t1 - t0) / 2) ≤ (t1 - t0) / 2 := min_le_right _ _
    linarith
  have hs_mem : s ∈ Set.Icc ε T \ {t0} := ⟨⟨by linarith, by linarith⟩, hs_gt.ne'⟩
  have hs_dist : dist s t0 < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
    dsimp [s]
    have : min (δ / 2) ((t1 - t0) / 2) ≤ δ / 2 := min_le_left _ _
    linarith
  have hpos : 0 < slope f t0 s := hball hs_dist hs_mem
  rw [slope_def_field, hf0, div_pos_iff_of_pos_right (sub_pos.mpr hs_gt)] at hpos
  exact ⟨s, ⟨hs_gt, hs_lt⟩, by linarith⟩

/-- General finite-dimensional shooting theorem (`Proposition 5.1` and Section 7 `K^m` shooting):
branches on whether the product `Fin m → LyapVec sp` (with equivalent coordinates in `sp.F`) is
trivial (`m = 0` or `Subsingleton sp.F`, handled directly by the energy argument without Brouwer)
or nontrivial (`1 ≤ m` and `Nontrivial sp.F`, handled via continuous first-contact time
`τ : K^m → [ε, T)` and `BrouwerNoRetraction`). -/
theorem finite_dim_shooting_engine
    {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    (brouwer : BrouwerNoRetraction)
    {m : ℕ} {M ε T : ℝ}
    (_hM : 0 < M) (hεT : ε < T)
    (E_sup : (Fin m → sp.F) → Fin m → ℝ → ℝ)
    (c_traj : (Fin m → sp.F) → Fin m → ℝ → sp.F)
    (c_deriv : (Fin m → sp.F) → Fin m → ℝ → sp.F)
    (hE_cont : ∀ k : Fin m, ContinuousOn (fun p : (Fin m → sp.F) × ℝ => E_sup p.1 k p.2)
      (Set.univ ×ˢ Set.Icc ε T))
    (hc_cont : ∀ k : Fin m, ContinuousOn (fun p : (Fin m → sp.F) × ℝ => c_traj p.1 k p.2)
      (Set.univ ×ˢ Set.Icc ε T))
    (hc_deriv : ∀ (ξ : Fin m → sp.F) (k : Fin m) (t : ℝ), t ∈ Set.Icc ε T →
      HasDerivWithinAt (fun q => c_traj ξ k q) (c_deriv ξ k t) (Set.Icc ε T) t)
    (h_init_coord : ∀ ξ : Fin m → sp.F, (∀ k, sp.lyapNorm (ξ k) ≤ 1) →
      ∀ k : Fin m, c_traj ξ k ε = ξ k)
    (h_init_energy : ∀ ξ : Fin m → sp.F, (∀ k, sp.lyapNorm (ξ k) ≤ 1) →
      ∀ k : Fin m, E_sup ξ k ε < M ^ 2)
    (h_strict_energy : ∀ (ξ : Fin m → sp.F) (t : ℝ), t ∈ Set.Icc ε T →
      (∀ k, sp.lyapNorm (ξ k) ≤ 1) →
      (∀ k, ∀ q ∈ Set.Icc ε t, E_sup ξ k q ≤ M ^ 2 ∧ sp.lyapNorm (c_traj ξ k q) ≤ 1) →
      ∀ k : Fin m, E_sup ξ k t < M ^ 2)
    (h_outward : ∀ (ξ : Fin m → sp.F) (t : ℝ), t ∈ Set.Icc ε T →
      (∀ k, sp.lyapNorm (ξ k) ≤ 1) →
      (∀ k, ∀ q ∈ Set.Icc ε t, E_sup ξ k q ≤ M ^ 2 ∧ sp.lyapNorm (c_traj ξ k q) ≤ 1) →
      ∀ k : Fin m, sp.lyapNorm (c_traj ξ k t) = 1 →
        0 < sp.lyapInner (c_traj ξ k t) (c_deriv ξ k t)) :
    ∃ ξ : Fin m → sp.F,
      (∀ k : Fin m, sp.lyapNorm (ξ k) ≤ 1) ∧
      ∀ k : Fin m, ∀ t ∈ Set.Icc ε T,
        E_sup ξ k t ≤ M ^ 2 ∧ sp.lyapNorm (c_traj ξ k t) ≤ 1 := by
  -- Helper: if `lyapNorm (c_traj ξ k q) ≤ 1` holds on `[ε, t1]`, then `E_sup ξ k q ≤ M²` holds on `[ε, t1]`.
  have hEnergy_of_coord : ∀ (ξ : Fin m → sp.F) (t1 : ℝ),
      (∀ k, sp.lyapNorm (ξ k) ≤ 1) → t1 ∈ Set.Icc ε T →
      (∀ k, ∀ q ∈ Set.Icc ε t1, sp.lyapNorm (c_traj ξ k q) ≤ 1) →
      ∀ k, ∀ q ∈ Set.Icc ε t1, E_sup ξ k q ≤ M ^ 2 := by
    intro ξ t1 hξ ht1 hc_bd
    by_contra hfail
    push Not at hfail
    let S_bad : Set ℝ := { q ∈ Set.Icc ε t1 | ∃ k : Fin m, M ^ 2 ≤ E_sup ξ k q }
    have hS_ne : S_bad.Nonempty := by
      rcases hfail with ⟨k, q, hq, hgt⟩
      exact ⟨q, hq, k, hgt.le⟩
    have hS_bdd : BddBelow S_bad := ⟨ε, fun q hq => hq.1.1⟩
    let t_star := sInf S_bad
    have ht_star_ge : ε ≤ t_star := le_csInf hS_ne (fun q hq => hq.1.1)
    have ht_star_le : t_star ≤ t1 := le_trans (csInf_le hS_bdd hS_ne.some_mem) hS_ne.some_mem.1.2
    have hS_closed : IsClosed S_bad := by
      have heq : S_bad = ⋃ k : Fin m, { q ∈ Set.Icc ε t1 | M ^ 2 ≤ E_sup ξ k q } := by
        ext q; simp [S_bad]
      rw [heq]
      refine isClosed_iUnion_of_finite fun k => ?_
      have hcont_k : ContinuousOn (fun q : ℝ => E_sup ξ k q) (Set.Icc ε t1) := by
        have h1 : ContinuousOn (fun q : ℝ => (ξ, q)) (Set.Icc ε t1) :=
          (continuous_const.prodMk continuous_id).continuousOn
        have hsub : (fun q : ℝ => (ξ, q)) '' Set.Icc ε t1 ⊆ Set.univ ×ˢ Set.Icc ε T := by
          rintro _ ⟨q, hq, rfl⟩; exact ⟨trivial, hq.1, le_trans hq.2 ht1.2⟩
        exact (hE_cont k).comp h1 (fun q hq => hsub ⟨q, hq, rfl⟩)
      exact hcont_k.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have ht_star_mem : t_star ∈ S_bad := hS_closed.csInf_mem hS_ne hS_bdd
    have hbefore : ∀ k, ∀ q ∈ Set.Icc ε t_star, E_sup ξ k q ≤ M ^ 2 ∧ sp.lyapNorm (c_traj ξ k q) ≤ 1 := by
      intro k q hq
      refine ⟨?_, hc_bd k q ⟨hq.1, le_trans hq.2 ht_star_le⟩⟩
      by_cases hlt : q < t_star
      · by_contra hgt
        push Not at hgt
        have hmem : q ∈ S_bad := ⟨⟨hq.1, le_trans hq.2 ht_star_le⟩, k, hgt.le⟩
        exact not_lt_of_ge (csInf_le hS_bdd hmem) hlt
      · have hqeq : q = t_star := le_antisymm hq.2 (not_lt.mp hlt)
        rw [hqeq]
        by_cases heq_eps : t_star = ε
        · rw [heq_eps]; exact (h_init_energy ξ hξ k).le
        · have hgt_eps : ε < t_star := lt_of_le_of_ne ht_star_ge (Ne.symm heq_eps)
          have hcont_k : ContinuousOn (fun r : ℝ => E_sup ξ k r) (Set.Icc ε t_star) := by
            have h1 : ContinuousOn (fun r : ℝ => (ξ, r)) (Set.Icc ε t_star) :=
              (continuous_const.prodMk continuous_id).continuousOn
            exact (hE_cont k).comp h1 (fun r hr => ⟨trivial, hr.1, le_trans hr.2 (le_trans ht_star_le ht1.2)⟩)
          have htend : Filter.Tendsto (fun r => E_sup ξ k r) (nhdsWithin t_star (Set.Iio t_star))
              (nhds (E_sup ξ k t_star)) := by
            have hcw := hcont_k t_star ⟨ht_star_ge, le_rfl⟩
            have hle_filt : nhdsWithin t_star (Set.Ioo ε t_star) ≤ nhdsWithin t_star (Set.Icc ε t_star) :=
              nhdsWithin_mono t_star Set.Ioo_subset_Icc_self
            have hIoo : Set.Ioo ε t_star ∈ nhdsWithin t_star (Set.Iio t_star) :=
              Ioo_mem_nhdsLT hgt_eps
            exact (hcw.mono_left hle_filt).mono_left (nhdsWithin_le_iff.mpr hIoo)
          refine le_of_tendsto htend ?_
          filter_upwards [Ioo_mem_nhdsLT hgt_eps] with r hr
          by_contra hgt
          push Not at hgt
          have hmem : r ∈ S_bad := ⟨⟨hr.1.le, le_trans hr.2.le ht_star_le⟩, k, hgt.le⟩
          exact not_lt_of_ge (csInf_le hS_bdd hmem) hr.2
    rcases ht_star_mem.2 with ⟨k_bad, hk_bad⟩
    have hstr := h_strict_energy ξ t_star ⟨ht_star_ge, le_trans ht_star_le ht1.2⟩ hξ hbefore k_bad
    linarith
  -- Case split: trivial (`m = 0` or `Subsingleton sp.F`) vs nontrivial (`1 ≤ m` and `Nontrivial sp.F`).
  by_cases htriv : m = 0 ∨ Subsingleton sp.F
  · refine ⟨0, fun k => by simp [LyapVec.lyapNorm_zero], ?_⟩
    have hc0 : ∀ k : Fin m, ∀ q ∈ Set.Icc ε T, sp.lyapNorm (c_traj 0 k q) ≤ 1 := by
      intro k q _
      rcases htriv with rfl | hsub
      · exact Fin.elim0 k
      · rw [Subsingleton.elim (c_traj 0 k q) 0, LyapVec.lyapNorm_zero]
        exact zero_le_one
    have hE0 := hEnergy_of_coord 0 T (fun k => by simp [LyapVec.lyapNorm_zero]) ⟨hεT.le, le_rfl⟩ hc0
    exact fun k t ht => ⟨hE0 k t ht, hc0 k t ht⟩
  · push Not at htriv
    rcases htriv with ⟨hm_ne, hF_nontriv⟩
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
    have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    have : Nontrivial (LyapVec sp) := by
      rcases exists_pair_ne sp.F with ⟨x, y, hxy⟩
      exact ⟨⟨⟨x⟩, ⟨y⟩, fun h => hxy (congrArg LyapVec.val h)⟩⟩
    have : Nontrivial (Fin m → LyapVec sp) := inferInstance
    by_contra hno_good
    -- Helper: convert between `Fin m → LyapVec sp` and `Fin m → sp.F`.
    let fromL : (Fin m → LyapVec sp) → (Fin m → sp.F) := fun ξ k => (ξ k).val
    let toL : (Fin m → sp.F) → (Fin m → LyapVec sp) := fun ξ k => ⟨ξ k⟩
    have hfromL_cont : Continuous fromL :=
      continuous_pi fun k => LyapVec.continuous_val.comp (continuous_apply k)
    have htoL_cont : Continuous toL :=
      continuous_pi fun k => LyapVec.continuous_mk.comp (continuous_apply k)
    have hball_iff : ∀ ξ : Fin m → LyapVec sp,
        ξ ∈ Metric.closedBall (0 : Fin m → LyapVec sp) 1 ↔ ∀ k : Fin m, sp.lyapNorm (fromL ξ k) ≤ 1 := by
      intro ξ
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      rfl
    have hnorm_eq : ∀ ξ : Fin m → LyapVec sp,
        ‖ξ‖ = Finset.univ.sup' Finset.univ_nonempty (fun k : Fin m => sp.lyapNorm (fromL ξ k)) := by
      intro ξ
      apply le_antisymm
      · have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin m => sp.lyapNorm (fromL ξ k)) :=
          le_trans (Real.sqrt_nonneg _) (Finset.le_sup' (fun k : Fin m => sp.lyapNorm (fromL ξ k))
            (Finset.mem_univ ⟨0, hm_pos⟩))
        rw [pi_norm_le_iff_of_nonneg hsup_nn]
        intro k
        exact Finset.le_sup' (fun j : Fin m => sp.lyapNorm (fromL ξ j)) (Finset.mem_univ k)
      · refine Finset.sup'_le _ _ fun k _ => ?_
        exact norm_le_pi_norm ξ k
    let M_norm : (Fin m → LyapVec sp) → ℝ → ℝ :=
      fun ξ t => ‖toL (fun k => c_traj (fromL ξ) k t)‖
    have hM_cont : ContinuousOn (fun p : (Fin m → LyapVec sp) × ℝ => M_norm p.1 p.2)
        (Set.univ ×ˢ Set.Icc ε T) := by
      have hpair : ContinuousOn (fun p : (Fin m → LyapVec sp) × ℝ => (fromL p.1, p.2))
          (Set.univ ×ˢ Set.Icc ε T) :=
        ((hfromL_cont.comp continuous_fst).prodMk continuous_snd).continuousOn
      have hvec : ContinuousOn (fun p : (Fin m → LyapVec sp) × ℝ =>
          fun k : Fin m => c_traj (fromL p.1) k p.2) (Set.univ ×ˢ Set.Icc ε T) := by
        rw [continuousOn_pi]
        intro k
        exact (hc_cont k).comp hpair (fun p hp => ⟨trivial, hp.2⟩)
      exact (continuous_norm.comp htoL_cont).comp_continuousOn hvec
    have hM_le_one_iff : ∀ ξ t,
        M_norm ξ t ≤ 1 ↔ ∀ k : Fin m, sp.lyapNorm (c_traj (fromL ξ) k t) ≤ 1 := by
      intro ξ t
      change ‖toL (fun k => c_traj (fromL ξ) k t)‖ ≤ 1 ↔ _
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      rfl
    have hM_init : ∀ ξ ∈ Metric.closedBall (0 : Fin m → LyapVec sp) 1,
        M_norm ξ ε = ‖ξ‖ := by
      intro ξ hξ
      have hξ' := (hball_iff ξ).mp hξ
      have heq : toL (fun k => c_traj (fromL ξ) k ε) = ξ := by
        ext k
        change c_traj (fromL ξ) k ε = (ξ k).val
        exact h_init_coord (fromL ξ) hξ' k
      change ‖toL (fun k => c_traj (fromL ξ) k ε)‖ = ‖ξ‖
      rw [heq]
    have hM_cont_t : ∀ ξ, ContinuousOn (fun t : ℝ => M_norm ξ t) (Set.Icc ε T) := fun ξ =>
      ContinuousOn.comp (g := fun p : (Fin m → LyapVec sp) × ℝ => M_norm p.1 p.2)
        (f := fun t : ℝ => (ξ, t)) hM_cont
        (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨trivial, ht⟩)
    let B_hit : (Fin m → LyapVec sp) → Set ℝ := fun ξ => { t ∈ Set.Icc ε T | 1 ≤ M_norm ξ t }
    have hB_closed : ∀ ξ, IsClosed (B_hit ξ) := fun ξ =>
      (hM_cont_t ξ).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hB_bdd : ∀ ξ, BddBelow (B_hit ξ) := fun _ => ⟨ε, fun _ ht => ht.1.1⟩
    -- Every `ξ ∈ K^m` must hit `M_norm ξ t ≥ 1` strictly before `T`.
    have hB_lt_T : ∀ ξ ∈ Metric.closedBall (0 : Fin m → LyapVec sp) 1,
        ∃ t ∈ Set.Ico ε T, 1 ≤ M_norm ξ t := by
      intro ξ hξ
      by_contra hno
      push Not at hno
      have hle_all : ∀ t ∈ Set.Icc ε T, M_norm ξ t ≤ 1 := by
        intro t ht
        by_cases hlt : t < T
        · exact (hno t ⟨ht.1, hlt⟩).le
        · have htT : t = T := le_antisymm ht.2 (not_lt.mp hlt)
          rw [htT]
          have hct : ContinuousOn (fun q : ℝ => M_norm ξ q) (Set.Icc ε T) := hM_cont_t ξ
          have htend : Filter.Tendsto (fun q => M_norm ξ q) (nhdsWithin T (Set.Iio T))
              (nhds (M_norm ξ T)) := by
            have hcw := hct T ⟨hεT.le, le_rfl⟩
            have hle_f : nhdsWithin T (Set.Ioo ε T) ≤ nhdsWithin T (Set.Icc ε T) :=
              nhdsWithin_mono T Set.Ioo_subset_Icc_self
            exact (hcw.mono_left hle_f).mono_left (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsLT hεT))
          refine le_of_tendsto htend ?_
          filter_upwards [Ioo_mem_nhdsLT hεT] with q hq
          exact (hno q ⟨hq.1.le, hq.2⟩).le
      have hc_bd : ∀ k, ∀ q ∈ Set.Icc ε T, sp.lyapNorm (c_traj (fromL ξ) k q) ≤ 1 :=
        fun k q hq => (hM_le_one_iff ξ q).mp (hle_all q hq) k
      have hE_bd := hEnergy_of_coord (fromL ξ) T ((hball_iff ξ).mp hξ) ⟨hεT.le, le_rfl⟩ hc_bd
      exact hno_good ⟨fromL ξ, (hball_iff ξ).mp hξ, fun k t ht => ⟨hE_bd k t ht, hc_bd k t ht⟩⟩
    let τ : (Fin m → LyapVec sp) → ℝ := fun ξ => sInf (B_hit ξ)
    have hτ_mem : ∀ ξ ∈ Metric.closedBall (0 : Fin m → LyapVec sp) 1, τ ξ ∈ B_hit ξ := by
      intro ξ hξ
      rcases hB_lt_T ξ hξ with ⟨t, ht, hge⟩
      exact (hB_closed ξ).csInf_mem ⟨t, ⟨ht.1, ht.2.le⟩, hge⟩ (hB_bdd ξ)
    have hτ_lt_T : ∀ ξ ∈ Metric.closedBall (0 : Fin m → LyapVec sp) 1, τ ξ < T := by
      intro ξ hξ
      rcases hB_lt_T ξ hξ with ⟨t, ht, hge⟩
      exact lt_of_le_of_lt (csInf_le (hB_bdd ξ) ⟨⟨ht.1, ht.2.le⟩, hge⟩) ht.2
    have hτ_ge_eps : ∀ ξ ∈ Metric.closedBall (0 : Fin m → LyapVec sp) 1, ε ≤ τ ξ :=
      fun ξ hξ => (hτ_mem ξ hξ).1.1
    have hM_before_τ : ∀ ξ ∈ Metric.closedBall (0 : Fin m → LyapVec sp) 1,
        ∀ q ∈ Set.Icc ε (τ ξ), M_norm ξ q ≤ 1 := by
      intro ξ hξ q hq
      by_cases hlt : q < τ ξ
      · by_contra hgt
        push Not at hgt
        have hqmem : q ∈ B_hit ξ := ⟨⟨hq.1, le_trans hq.2 (hτ_lt_T ξ hξ).le⟩, hgt.le⟩
        exact not_lt_of_ge (csInf_le (hB_bdd ξ) hqmem) hlt
      · have hqeq : q = τ ξ := le_antisymm hq.2 (not_lt.mp hlt)
        rw [hqeq]
        by_cases heps : τ ξ = ε
        · rw [heps, hM_init ξ hξ]
          simpa [Metric.mem_closedBall, dist_zero_right] using hξ
        · have hgt_eps : ε < τ ξ := lt_of_le_of_ne (hτ_ge_eps ξ hξ) (Ne.symm heps)
          have hct : ContinuousOn (fun r : ℝ => M_norm ξ r) (Set.Icc ε (τ ξ)) :=
            (hM_cont_t ξ).mono (Set.Icc_subset_Icc_right (hτ_lt_T ξ hξ).le)
          have htend : Filter.Tendsto (fun r => M_norm ξ r) (nhdsWithin (τ ξ) (Set.Iio (τ ξ)))
              (nhds (M_norm ξ (τ ξ))) := by
            have hcw := hct (τ ξ) ⟨hτ_ge_eps ξ hξ, le_rfl⟩
            have hle_f : nhdsWithin (τ ξ) (Set.Ioo ε (τ ξ)) ≤ nhdsWithin (τ ξ) (Set.Icc ε (τ ξ)) :=
              nhdsWithin_mono (τ ξ) Set.Ioo_subset_Icc_self
            exact (hcw.mono_left hle_f).mono_left (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsLT hgt_eps))
          refine le_of_tendsto htend ?_
          filter_upwards [Ioo_mem_nhdsLT hgt_eps] with r hr
          by_contra hgt
          push Not at hgt
          have hrmem : r ∈ B_hit ξ := ⟨⟨hr.1.le, le_trans hr.2.le (hτ_lt_T ξ hξ).le⟩, hgt.le⟩
          exact not_lt_of_ge (csInf_le (hB_bdd ξ) hrmem) hr.2
    have hM_at_τ : ∀ ξ ∈ Metric.closedBall (0 : Fin m → LyapVec sp) 1,
        M_norm ξ (τ ξ) = 1 :=
      fun ξ hξ => le_antisymm (hM_before_τ ξ hξ (τ ξ) ⟨hτ_ge_eps ξ hξ, le_rfl⟩) (hτ_mem ξ hξ).2
    have hτ_sphere : ∀ ξ ∈ Metric.sphere (0 : Fin m → LyapVec sp) 1, τ ξ = ε := by
      intro ξ hξ
      have hball : ξ ∈ Metric.closedBall (0 : Fin m → LyapVec sp) 1 := Metric.sphere_subset_closedBall hξ
      have h1 : M_norm ξ ε = 1 := by
        rw [hM_init ξ hball]
        simpa [Metric.mem_sphere, dist_zero_right] using hξ
      exact le_antisymm (csInf_le (hB_bdd ξ) ⟨⟨le_rfl, hεT.le⟩, h1.ge⟩) (hτ_ge_eps ξ hball)
    -- Continuity of the first-contact time `τ` on `closedBall 0 1`.
    have hτ_cont : ContinuousOn τ (Metric.closedBall (0 : Fin m → LyapVec sp) 1) := by
      intro ξ hξ
      rw [Metric.continuousWithinAt_iff]
      intro δ hδ
      -- Upper semicontinuity from strict outward derivative at an active coordinate `k_act`.
      have husc : ∀ᶠ ξ' in nhdsWithin ξ (Metric.closedBall (0 : Fin m → LyapVec sp) 1),
          τ ξ' < τ ξ + δ := by
        have hsup_eq := hnorm_eq (toL (fun k => c_traj (fromL ξ) k (τ ξ)))
        change M_norm ξ (τ ξ) = Finset.univ.sup' Finset.univ_nonempty
          (fun k : Fin m => sp.lyapNorm (c_traj (fromL ξ) k (τ ξ))) at hsup_eq
        rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun k : Fin m => sp.lyapNorm (c_traj (fromL ξ) k (τ ξ))) with ⟨k_act, _, hk_eq⟩
        have hk_one : sp.lyapNorm (c_traj (fromL ξ) k_act (τ ξ)) = 1 := by
          rw [← hk_eq, ← hsup_eq, hM_at_τ ξ hξ]
        have hc_bd_τ : ∀ k, ∀ q ∈ Set.Icc ε (τ ξ), sp.lyapNorm (c_traj (fromL ξ) k q) ≤ 1 :=
          fun k q hq => (hM_le_one_iff ξ q).mp (hM_before_τ ξ hξ q hq) k
        have hE_bd_τ := hEnergy_of_coord (fromL ξ) (τ ξ) ((hball_iff ξ).mp hξ)
          ⟨hτ_ge_eps ξ hξ, (hτ_lt_T ξ hξ).le⟩ hc_bd_τ
        have hout := h_outward (fromL ξ) (τ ξ) ⟨hτ_ge_eps ξ hξ, (hτ_lt_T ξ hξ).le⟩
          ((hball_iff ξ).mp hξ) (fun k q hq => ⟨hE_bd_τ k q hq, hc_bd_τ k q hq⟩) k_act hk_one
        have hderiv_sq := lyapNormSq_hasDerivWithinAt sp
          (hc_deriv (fromL ξ) k_act (τ ξ) ⟨hτ_ge_eps ξ hξ, (hτ_lt_T ξ hξ).le⟩)
        have hsq_one : sp.lyapNormSq (c_traj (fromL ξ) k_act (τ ξ)) = 1 := by
          have := Real.sq_sqrt (lyapNormSq_nonneg sp (c_traj (fromL ξ) k_act (τ ξ)))
          change sp.lyapNorm (c_traj (fromL ξ) k_act (τ ξ)) ^ 2 = sp.lyapNormSq _ at this
          rw [hk_one, one_pow] at this
          exact this.symm
        let t1 := min T (τ ξ + δ)
        have ht1_gt : τ ξ < t1 := lt_min (hτ_lt_T ξ hξ) (by linarith)
        have ht1_le : t1 ≤ T := min_le_left _ _
        rcases exists_gt_one_after_pos_deriv (hτ_ge_eps ξ hξ) ht1_gt ht1_le hsq_one
          (by linarith) hderiv_sq with ⟨s, hs_mem, hs_gt⟩
        have hMs_gt : 1 < M_norm ξ s := by
          have hk_gt : 1 < sp.lyapNorm (c_traj (fromL ξ) k_act s) := by
            have h1 := Real.sqrt_lt_sqrt zero_le_one hs_gt
            rwa [Real.sqrt_one] at h1
          have hle_M : sp.lyapNorm (c_traj (fromL ξ) k_act s) ≤ M_norm ξ s :=
            norm_le_pi_norm (toL (fun k => c_traj (fromL ξ) k s)) k_act
          linarith
        have hcont_s : Continuous (fun ξ' : Fin m → LyapVec sp => M_norm ξ' s) := by
          have hs_Icc : s ∈ Set.Icc ε T := ⟨le_trans (hτ_ge_eps ξ hξ) hs_mem.1.le,
            le_trans hs_mem.2.le ht1_le⟩
          have h1 : Continuous (fun ξ' : Fin m → LyapVec sp => (ξ', s)) :=
            continuous_id.prodMk continuous_const
          rw [← continuousOn_univ]
          exact ContinuousOn.comp (g := fun p : (Fin m → LyapVec sp) × ℝ => M_norm p.1 p.2)
            (f := fun ξ' : Fin m → LyapVec sp => (ξ', s)) hM_cont
            h1.continuousOn (fun _ _ => ⟨trivial, hs_Icc⟩)
        have hev_gt : ∀ᶠ ξ' in nhds ξ, 1 < M_norm ξ' s :=
          (hcont_s.tendsto ξ).eventually (Ioi_mem_nhds hMs_gt)
        filter_upwards [nhdsWithin_le_nhds hev_gt] with ξ' hξ'
        have hs_hit : s ∈ B_hit ξ' :=
          ⟨⟨le_trans (hτ_ge_eps ξ hξ) hs_mem.1.le, le_trans hs_mem.2.le ht1_le⟩, hξ'.le⟩
        calc τ ξ' ≤ s := csInf_le (hB_bdd ξ') hs_hit
          _ < t1 := hs_mem.2
          _ ≤ τ ξ + δ := min_le_right _ _
      -- Lower semicontinuity from compactness of `[ε, τ ξ - δ]` when `ε < τ ξ`.
      have hlsc : ∀ᶠ ξ' in nhdsWithin ξ (Metric.closedBall (0 : Fin m → LyapVec sp) 1),
          τ ξ - δ < τ ξ' := by
        by_cases hsmall : τ ξ - δ < ε
        · filter_upwards [self_mem_nhdsWithin] with ξ' hξ'
          exact lt_of_lt_of_le hsmall (hτ_ge_eps ξ' hξ')
        · push Not at hsmall
          let s := τ ξ - δ
          have hs_lt : s < τ ξ := by dsimp [s]; linarith
          have hs_ge : ε ≤ s := hsmall
          have hlt_all : ∀ q ∈ Set.Icc ε s, M_norm ξ q < 1 := by
            intro q hq
            by_contra hge
            push Not at hge
            have hqhit : q ∈ B_hit ξ := ⟨⟨hq.1, le_trans hq.2 (le_trans hs_lt.le (hτ_lt_T ξ hξ).le)⟩, hge⟩
            exact not_lt_of_ge (csInf_le (hB_bdd ξ) hqhit) (lt_of_le_of_lt hq.2 hs_lt)
          -- Tube lemma on compact `[ε, s]` for the open set `{(ξ', q) | M_norm ξ' q < 1}`.
          have htube : ∀ q ∈ Set.Icc ε s, ∃ U ∈ nhds ξ, ∃ V ∈ nhds q,
              ∀ ξ' ∈ U, ∀ q' ∈ V ∩ Set.Icc ε s, M_norm ξ' q' < 1 := by
            intro q hq
            have hq_Icc : q ∈ Set.Icc ε T := ⟨hq.1, le_trans hq.2 (le_trans hs_lt.le (hτ_lt_T ξ hξ).le)⟩
            have hcw := hM_cont (ξ, q) ⟨trivial, hq_Icc⟩
            have hev := hcw.eventually (Iio_mem_nhds (hlt_all q hq))
            rw [nhdsWithin_prod_eq, nhdsWithin_univ, Filter.eventually_prod_iff] at hev
            rcases hev with ⟨p, hp, r, hr, hpr⟩
            refine ⟨{ξ' | p ξ'}, hp, {q' | q' ∈ Set.Icc ε T → r q'}, ?_, ?_⟩
            · rw [eventually_nhdsWithin_iff] at hr
              exact hr
            · intro ξ' hξ' q' ⟨hqV, hqI⟩
              have hqT : q' ∈ Set.Icc ε T := ⟨hqI.1, le_trans hqI.2 (le_trans hs_lt.le (hτ_lt_T ξ hξ).le)⟩
              exact hpr hξ' (hqV hqT)
          have hcomp : IsCompact (Set.Icc ε s) := isCompact_Icc
          have hfin : ∃ t : Finset ℝ, (↑t : Set ℝ) ⊆ Set.Icc ε s ∧
              ∃ U : ℝ → Set (Fin m → LyapVec sp), ∃ V : ℝ → Set ℝ,
                (∀ q ∈ t, U q ∈ nhds ξ ∧ IsOpen (V q) ∧
                  ∀ ξ' ∈ U q, ∀ q' ∈ V q ∩ Set.Icc ε s, M_norm ξ' q' < 1) ∧
                Set.Icc ε s ⊆ ⋃ q ∈ t, V q := by
            choose U hU V hV hUV using htube
            let Vopen : ℝ → Set ℝ := fun q => if hq : q ∈ Set.Icc ε s then interior (V q hq) else ∅
            have hVopen_open : ∀ q ∈ Set.Icc ε s, IsOpen (Vopen q) := by
              intro q hq; dsimp [Vopen]; simp only [hq, ↓reduceDIte]; exact isOpen_interior
            have hcov : Set.Icc ε s ⊆ ⋃ q ∈ Set.Icc ε s, Vopen q := by
              intro q hq
              refine Set.mem_biUnion hq ?_
              dsimp [Vopen]; simp only [hq, ↓reduceDIte]
              exact mem_interior_iff_mem_nhds.mpr (hV q hq)
            rcases hcomp.elim_finite_subcover_image hVopen_open hcov with
              ⟨t, ht_sub, ht_fin, ht_cov⟩
            refine ⟨ht_fin.toFinset, by simpa using ht_sub,
              fun q => if hq : q ∈ Set.Icc ε s then U q hq else Set.univ,
              Vopen, ?_, ?_⟩
            · intro q hq
              have hqI : q ∈ Set.Icc ε s := ht_sub (ht_fin.mem_toFinset.mp hq)
              simp only [hqI, ↓reduceDIte]
              refine ⟨hU q hqI, hVopen_open q hqI, fun ξ' hξ' q' ⟨hq'V, hq'I⟩ => ?_⟩
              dsimp [Vopen] at hq'V
              simp only [hqI, ↓reduceDIte] at hq'V
              exact hUV q hqI ξ' hξ' q' ⟨interior_subset hq'V, hq'I⟩
            · intro q hq
              rcases Set.mem_iUnion₂.mp (ht_cov hq) with ⟨q0, hq0t, hqV⟩
              exact Set.mem_iUnion₂.mpr ⟨q0, ht_fin.mem_toFinset.mpr hq0t, hqV⟩
          rcases hfin with ⟨t, _, U, V, hUV, hcov⟩
          have hU_nhds : (⋂ q ∈ t, U q) ∈ nhds ξ :=
            (Filter.biInter_finset_mem t).mpr (fun q hq => (hUV q hq).1)
          filter_upwards [nhdsWithin_le_nhds hU_nhds, self_mem_nhdsWithin] with ξ' hξ'U hξ'B
          by_contra hle
          push Not at hle
          have hτ_mem' : τ ξ' ∈ Set.Icc ε s := ⟨hτ_ge_eps ξ' hξ'B, hle⟩
          rcases Set.mem_iUnion₂.mp (hcov hτ_mem') with ⟨q0, hq0t, hτV⟩
          have hlt1 := (hUV q0 hq0t).2.2 ξ' (Set.mem_iInter₂.mp hξ'U q0 hq0t) (τ ξ') ⟨hτV, hτ_mem'⟩
          rw [hM_at_τ ξ' hξ'B] at hlt1
          exact lt_irrefl 1 hlt1
      have hboth := husc.and hlsc
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hboth
      rcases hboth with ⟨η, hη, hball⟩
      refine ⟨η, hη, fun ξ' hξ'B hdist => ?_⟩
      rcases hball hdist hξ'B with ⟨hup, hlo⟩
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    -- Continuous retraction `r : K^m → ∂K^m` contradicting Brouwer's no-retraction theorem.
    let retr : (Fin m → LyapVec sp) → (Fin m → LyapVec sp) :=
      fun ξ => toL (fun k => c_traj (fromL ξ) k (τ ξ))
    have hretr_cont : ContinuousOn retr (Metric.closedBall (0 : Fin m → LyapVec sp) 1) := by
      have hpair : ContinuousOn (fun ξ : Fin m → LyapVec sp => (fromL ξ, τ ξ))
          (Metric.closedBall (0 : Fin m → LyapVec sp) 1) :=
        (hfromL_cont.continuousOn).prodMk hτ_cont
      have hvec : ContinuousOn (fun ξ : Fin m → LyapVec sp =>
          fun k : Fin m => c_traj (fromL ξ) k (τ ξ))
          (Metric.closedBall (0 : Fin m → LyapVec sp) 1) := by
        rw [continuousOn_pi]
        intro k
        exact (hc_cont k).comp hpair (fun ξ hξ => ⟨trivial, hτ_ge_eps ξ hξ, (hτ_lt_T ξ hξ).le⟩)
      exact htoL_cont.comp_continuousOn hvec
    have hretr_norm : ∀ ξ ∈ Metric.closedBall (0 : Fin m → LyapVec sp) 1, ‖retr ξ‖ = 1 :=
      fun ξ hξ => hM_at_τ ξ hξ
    have hretr_id : ∀ ξ ∈ Metric.sphere (0 : Fin m → LyapVec sp) 1, retr ξ = ξ := by
      intro ξ hξ
      have hball : ξ ∈ Metric.closedBall (0 : Fin m → LyapVec sp) 1 := Metric.sphere_subset_closedBall hξ
      ext k
      change c_traj (fromL ξ) k (τ ξ) = (ξ k).val
      rw [hτ_sphere ξ hξ]
      exact h_init_coord (fromL ξ) ((hball_iff ξ).mp hball) k
    exact brouwer (Fin m → LyapVec sp) retr hretr_cont hretr_norm hretr_id

end NavierStokesPrevalence

