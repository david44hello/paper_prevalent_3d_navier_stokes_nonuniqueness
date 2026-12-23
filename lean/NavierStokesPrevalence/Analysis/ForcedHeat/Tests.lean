-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.ForcedHeat.Operators
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.ForcedHeat

open scoped BigOperators ContDiff ENNReal Topology
open MeasureTheory Filter Set

/-! # Smooth space-time tests as curves in `L²` -/

/-- Smooth compactly supported space-time vector fields. -/
def IsTest (ζ : ℝ × Space3 → Space3) : Prop := ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ

/-- The time derivative. -/
noncomputable def dt (ζ : ℝ × Space3 → Space3) (z : ℝ × Space3) : Space3 := fderiv ℝ ζ z (1, 0)

/-- The space derivatives. -/
noncomputable def dx (k : Fin 3) (ζ : ℝ × Space3 → Space3) (z : ℝ × Space3) : Space3 := fderiv ℝ ζ z (0, basis3 k)

variable {ζ : ℝ × Space3 → Space3}

theorem IsTest.dt (h : IsTest ζ) : IsTest (dt ζ) :=
  ⟨(h.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, h.2.fderiv_apply ℝ _⟩

theorem IsTest.dx (h : IsTest ζ) (k : Fin 3) : IsTest (dx k ζ) :=
  ⟨(h.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, h.2.fderiv_apply ℝ _⟩

theorem IsTest.differentiable (h : IsTest ζ) : Differentiable ℝ ζ := h.1.differentiable (by simp)

theorem IsTest.isSmoothCompactVec (h : IsTest ζ) (t : ℝ) : IsSmoothCompactVec (fun x => ζ (t, x)) := by
  refine ⟨h.1.comp (contDiff_const.prodMk contDiff_id), ?_⟩
  refine HasCompactSupport.intro (h.2.isCompact.image continuous_snd) fun x hx => ?_
  by_contra h0
  exact hx ⟨(t, x), subset_tsupport _ h0, rfl⟩

theorem hasFDerivAt_slice (h : IsTest ζ) (t : ℝ) (x : Space3) :
    HasFDerivAt (fun y => ζ (t, y)) ((fderiv ℝ ζ (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ Space3)) x :=
  (h.differentiable (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)

theorem hasDerivAt_time (h : IsTest ζ) (t : ℝ) (x : Space3) : HasDerivAt (fun s => ζ (s, x)) (dt ζ (t, x)) t :=
  (h.differentiable (t, x)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

theorem timeDerivVec_eq (h : IsTest ζ) (t : ℝ) (x : Space3) : timeDerivVec ζ t x = dt ζ (t, x) :=
  (hasDerivAt_time h t x).deriv

theorem partialDerivVec_eq (h : IsTest ζ) (k : Fin 3) (t : ℝ) (x : Space3) :
    partialDerivVec k (fun y => ζ (t, y)) x = dx k ζ (t, x) := by
  unfold partialDerivVec
  rw [(hasFDerivAt_slice h t x).fderiv]
  rfl

theorem partialDerivScalar_eq (h : IsTest ζ) (k i : Fin 3) (t : ℝ) (x : Space3) :
    partialDerivScalar k (fun y => ζ (t, y) i) x = dx k ζ (t, x) i := by
  have h1 := (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp x (hasFDerivAt_slice h t x)
  unfold partialDerivScalar
  rw [show (fun y => ζ (t, y) i) = (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ) ∘ fun y => ζ (t, y) from rfl, h1.fderiv]
  rfl

theorem divVec_eq (h : IsTest ζ) (t : ℝ) (x : Space3) :
    divVec (fun y => ζ (t, y)) x = ∑ j, dx j ζ (t, x) j :=
  Finset.sum_congr rfl fun j _ => partialDerivScalar_eq h j j t x

theorem laplacianVec_eq (h : IsTest ζ) (t : ℝ) (x : Space3) :
    laplacianVec (fun y => ζ (t, y)) x = ∑ k, dx k (dx k ζ) (t, x) := by
  ext i
  have hsum : ∀ f : Fin 3 → Space3, (∑ k, f k) i = ∑ k, f k i := fun f => by simp
  rw [hsum]
  change ∑ k, partialDerivScalar k (fun y => gradScalar (fun y => ζ (t, y) i) y k) x = _
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← partialDerivScalar_eq (h.dx k) k i t x]
  congr 1
  ext y
  exact partialDerivScalar_eq h k i t y

/-! ## Slices as elements of `L²` -/

theorem IsTest.memLp (h : IsTest ζ) (t : ℝ) : MemLp (fun x => ζ (t, x)) 2 (volume : Measure Space3) :=
  (h.isSmoothCompactVec t).1.continuous.memLp_of_hasCompactSupport (h.isSmoothCompactVec t).2

open Classical in
/-- The slice `ζ(t, ·)` in `L²`. -/
noncomputable def slice (ζ : ℝ × Space3 → Space3) (t : ℝ) : L2Field :=
  if h : MemLp (fun x => ζ (t, x)) 2 (volume : Measure Space3) then h.toLp _ else 0

theorem slice_eq (h : IsTest ζ) (t : ℝ) : slice ζ t = (h.memLp t).toLp _ := dite_eq_left (h.memLp t)

theorem slice_ae (h : IsTest ζ) (t : ℝ) : slice ζ t =ᵐ[volume] fun x => ζ (t, x) := by
  rw [slice_eq h]
  exact (h.memLp t).coeFn_toLp

/-- The norm in `L²` of a bounded function with support in a fixed compact set. -/
theorem norm_toLp_le_of_bound {F : Space3 → Space3} (hF : MemLp F 2 (volume : Measure Space3)) {E : Set Space3}
    (hE : IsCompact E) {c : ℝ} (hc : 0 ≤ c) (hb : ∀ x, ‖F x‖ ≤ c) (hs : ∀ x ∉ E, F x = 0) :
    ‖hF.toLp F‖ ≤ c * ((volume E) ^ (1 / (2 : ℝ))).toReal := by
  have h1 := eLpNorm_sub_le_of_dist_bdd (volume : Measure Space3) (p := 2) (f := F) (g := 0) (s := E)
    ENNReal.ofNat_ne_top hE.measurableSet.nullMeasurableSet hc (by simpa using hF.aestronglyMeasurable)
    (by simpa using hb) (fun x hx => by_contra fun h => hx (hs x h)) (by simp)
  rw [sub_zero, ENNReal.toReal_ofNat] at h1
  rw [Lp.norm_toLp]
  have h2 : ENNReal.ofReal c * (volume E) ^ (1 / (2 : ℝ)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hE.measure_lt_top.ne)
  have h3 := ENNReal.toReal_mono h2 h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h3

/-- A compact set of points `x` that contains the supports of all slices. -/
theorem slice_support (ζ : ℝ × Space3 → Space3) (t : ℝ) (x : Space3) (hx : x ∉ Prod.snd '' tsupport ζ) : ζ (t, x) = 0 := by
  by_contra h0
  exact hx ⟨(t, x), subset_tsupport _ h0, rfl⟩

/-- Uniform continuity in time. -/
theorem uniform_time (h : IsTest ζ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s t : ℝ, |s - t| < δ → ∀ x, ‖ζ (s, x) - ζ (t, x)‖ ≤ ε := by
  have hu : UniformContinuous ζ := h.2.uniformContinuous_of_continuous h.1.continuous
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1 hu ε hε
  refine ⟨δ, hδ, fun s t hst x => ?_⟩
  rw [← dist_eq_norm]
  refine (hd ?_).le
  rw [Prod.dist_eq, dist_self, Real.dist_eq]
  exact max_lt hst hδ

theorem hasDerivAt_slice (h : IsTest ζ) (t : ℝ) : HasDerivAt (slice ζ) (slice (dt ζ) t) t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let E : Set Space3 := Prod.snd '' tsupport ζ ∪ Prod.snd '' tsupport (dt ζ)
  have hE : IsCompact E := (h.2.isCompact.image continuous_snd).union (h.dt.2.isCompact.image continuous_snd)
  let M : ℝ := ((volume E) ^ (1 / (2 : ℝ))).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hcM : 0 < c / (M + 1) := by positivity
  obtain ⟨δ, hδ, hd⟩ := uniform_time h.dt hcM
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
  have hpt : ∀ x, ‖ζ (s, x) - ζ (t, x) - (s - t) • dt ζ (t, x)‖ ≤ c / (M + 1) * ‖s - t‖ := by
    intro x
    have h1 : ∀ r ∈ Metric.ball t δ, HasDerivWithinAt (fun r => ζ (r, x) - r • dt ζ (t, x))
        (dt ζ (r, x) - dt ζ (t, x)) (Metric.ball t δ) r := by
      intro r _
      have h2 := (hasDerivAt_time h r x).sub ((hasDerivAt_id r).smul_const (dt ζ (t, x)))
      simp only [one_smul] at h2
      exact h2.hasDerivWithinAt
    have h3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le h1
      (fun r hr => hd r t (by simpa [Real.dist_eq] using hr) x) (convex_ball t δ) (Metric.mem_ball_self hδ) hs
    refine le_trans (le_of_eq ?_) h3
    congr 1
    rw [sub_smul]
    abel
  have hmem : MemLp (fun x => ζ (s, x) - ζ (t, x) - (s - t) • dt ζ (t, x)) 2 (volume : Measure Space3) :=
    ((h.memLp s).sub (h.memLp t)).sub ((h.dt.memLp t).const_smul (s - t))
  have heq : slice ζ s - slice ζ t - (s - t) • slice (dt ζ) t = hmem.toLp _ := by
    rw [slice_eq h, slice_eq h, slice_eq h.dt]
    rfl
  rw [heq]
  refine (norm_toLp_le_of_bound hmem hE (by positivity) hpt fun x hx => ?_).trans ?_
  · have h1 : x ∉ Prod.snd '' tsupport ζ := fun hx' => hx (Or.inl hx')
    have h2 : x ∉ Prod.snd '' tsupport (dt ζ) := fun hx' => hx (Or.inr hx')
    rw [slice_support ζ s x h1, slice_support ζ t x h1, slice_support (dt ζ) t x h2]
    simp
  · change c / (M + 1) * ‖s - t‖ * M ≤ c * ‖s - t‖
    have h1 : c / (M + 1) * M ≤ c := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    calc c / (M + 1) * ‖s - t‖ * M = (c / (M + 1) * M) * ‖s - t‖ := by ring
      _ ≤ c * ‖s - t‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

theorem continuous_slice (h : IsTest ζ) : Continuous (slice ζ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_slice h t).continuousAt

theorem integrable_inner_of_compact {f g : Space3 → Space3} (hf : Continuous f) (hg : Continuous g)
    (hgs : HasCompactSupport g) : Integrable (fun x => inner ℝ (f x) (g x)) (volume : Measure Space3) := by
  refine (hf.inner hg).integrable_of_hasCompactSupport ?_
  refine hgs.mono fun x hx h0 => hx ?_
  simp only [h0, inner_zero_right]

/-- Integration by parts for smooth compactly supported fields. -/
theorem integral_partialDerivVec {f η : Space3 → Space3} (hf : IsSmoothCompactVec f) (hη : IsSmoothCompactVec η) (i : Fin 3) :
    ∫ x : Space3, inner ℝ (partialDerivVec i f x) (η x) = -∫ x : Space3, inner ℝ (f x) (partialDerivVec i η x) := by
  have hf' : Continuous (fun x => fderiv ℝ f x (basis3 i)) := (hf.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hη' : Continuous (fun x => fderiv ℝ η x (basis3 i)) := (hη.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := (volume : Measure Space3)) (f := f) (g := η)
    (v := basis3 i) (B := innerSL ℝ) (integrable_inner_of_compact hf' hη.1.continuous hη.2)
    (integrable_inner_of_compact hf.1.continuous hη' (hη.2.fderiv_apply ℝ _))
    (integrable_inner_of_compact hf.1.continuous hη.1.continuous hη.2)
    (fun x _ => hf.1.differentiable (by simp) x) (fun x _ => hη.1.differentiable (by simp) x)
  have h' : ∫ x : Space3, inner ℝ (f x) (partialDerivVec i η x) = -∫ x : Space3, inner ℝ (partialDerivVec i f x) (η x) := h
  rw [h', neg_neg]

theorem isDeriv_slice (h : IsTest ζ) (t : ℝ) (k : Fin 3) : IsDeriv k (slice ζ t) (slice (dx k ζ) t) := by
  refine (weakGrad_iff (slice ζ t) fun k => slice (dx k ζ) t).1 (fun i η hη => ?_) k
  have h1 : ∫ x : Space3, inner ℝ (slice (dx i ζ) t x) (η x) =
      ∫ x : Space3, inner ℝ (partialDerivVec i (fun y => ζ (t, y)) x) (η x) := by
    refine integral_congr_ae ?_
    filter_upwards [slice_ae (h.dx i) t] with x hx
    rw [hx, partialDerivVec_eq h]
  have h2 : ∫ x : Space3, inner ℝ (slice ζ t x) (partialDerivVec i η x) =
      ∫ x : Space3, inner ℝ (ζ (t, x)) (partialDerivVec i η x) := by
    refine integral_congr_ae ?_
    filter_upwards [slice_ae h t] with x hx
    rw [hx]
  rw [h1, h2, integral_partialDerivVec (h.isSmoothCompactVec t) hη]

theorem slice_eq_zero (h : IsTest ζ) {t : ℝ} (ht : ∀ x, ζ (t, x) = 0) : slice ζ t = 0 := by
  refine Lp.ext ?_
  filter_upwards [slice_ae h t, Lp.coeFn_zero Space3 2 (volume : Measure Space3)] with x h1 h2
  rw [h1, h2, ht, Pi.zero_apply]

end NavierStokesPrevalence.ForcedHeat
