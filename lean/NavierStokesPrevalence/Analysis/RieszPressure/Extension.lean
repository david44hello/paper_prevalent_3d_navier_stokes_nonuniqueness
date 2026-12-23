-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Fourier
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.RieszPressure

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Extension of a bounded operator from `L² ∩ L^{5/3}` to `L² + L^{5/3}` -/

instance fact_one_le_five_thirds : Fact ((1 : ℝ≥0∞) ≤ (5 : ℝ≥0∞) / 3) := ⟨by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (NeZero.ne _)) (Or.inl ENNReal.ofNat_ne_top), one_mul]
  exact_mod_cast (by norm_num : (3 : ℕ) ≤ 5)⟩

theorem five_thirds_ne_top : ((5 : ℝ≥0∞) / 3) ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofNat_ne_top (NeZero.ne _)

theorem five_thirds_ne_zero : ((5 : ℝ≥0∞) / 3) ≠ 0 :=
  (lt_of_lt_of_le zero_lt_one fact_one_le_five_thirds.out).ne'

theorem five_thirds_toReal : ((5 : ℝ≥0∞) / 3).toReal = (5 : ℝ) / 3 := by
  rw [ENNReal.toReal_div]; norm_num

/-- Real functions in `L^{5/3}(ℝ³)`. -/
abbrev L53Scalar : Type := Lp ℝ ((5 : ℝ≥0∞) / 3) (volume : Measure Space3)

/-- Approximation by functions that lie in all `L^p` and are dominated by `2 |f|`. -/
theorem exists_simple_approx {f : Space3 → ℝ} (hf : MemLp f ((5 : ℝ≥0∞) / 3) (volume : Measure Space3)) :
    ∃ s : ℕ → Space3 → ℝ, (∀ n, ∀ p : ℝ≥0∞, MemLp (s n) p (volume : Measure Space3)) ∧ (∀ᵐ x : Space3, ∀ n, |s n x| ≤ 2 * |f x|) ∧
      Tendsto (fun n => eLpNorm (s n - f) ((5 : ℝ≥0∞) / 3) volume) atTop (𝓝 0) := by
  set f' := hf.aestronglyMeasurable.mk f with hf'def
  have hff' : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hmeas : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf' : MemLp f' ((5 : ℝ≥0∞) / 3) volume := hf.ae_eq hff'
  refine ⟨fun n => SimpleFunc.approxOn f' hmeas (Set.range f' ∪ {0}) 0 (by simp) n, fun n p => ?_, ?_, ?_⟩
  · have h1 := SimpleFunc.memLp_approxOn_range hmeas hf' n
    exact SimpleFunc.memLp_of_finite_measure_preimage p ((SimpleFunc.memLp_iff five_thirds_ne_zero five_thirds_ne_top).1 h1)
  · filter_upwards [hff'] with x hx n
    have h2 := SimpleFunc.norm_approxOn_zero_le hmeas (s := Set.range f' ∪ {0}) (by simp) x n
    simp only [Real.norm_eq_abs] at h2
    rw [hx]
    linarith
  · have h3 := SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm five_thirds_ne_top hmeas hf'.eLpNorm_lt_top
    refine h3.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [hff'] with x hx
    simp only [Pi.sub_apply, hx]

/-- The subspace `L² ∩ L^{5/3}` of `L²`. -/
def interSubmodule : Submodule ℝ L2Scalar where
  carrier := {f | MemLp f ((5 : ℝ≥0∞) / 3) (volume : Measure Space3)}
  zero_mem' := MemLp.zero.ae_eq (Lp.coeFn_zero ℝ 2 volume).symm
  add_mem' := fun {f g} hf hg => (hf.add hg).ae_eq (Lp.coeFn_add f g).symm
  smul_mem' := fun c f hf => (hf.const_smul c).ae_eq (Lp.coeFn_smul c f).symm

theorem mem_interSubmodule {f : L2Scalar} : f ∈ interSubmodule ↔ MemLp f ((5 : ℝ≥0∞) / 3) (volume : Measure Space3) := Iff.rfl

/-- A linear map into `L²` with values in `L^{5/3}`, as a map into `L^{5/3}`. -/
noncomputable def toL53 {V : Type*} [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] L2Scalar)
    (hT : ∀ v, MemLp (T v) ((5 : ℝ≥0∞) / 3) (volume : Measure Space3)) : V →ₗ[ℝ] L53Scalar where
  toFun v := (hT v).toLp
  map_add' v w := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff, map_add]
    exact Lp.coeFn_add _ _
  map_smul' c v := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff, map_smul]
    exact Lp.coeFn_smul _ _

theorem toL53_ae {V : Type*} [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] L2Scalar)
    (hT : ∀ v, MemLp (T v) ((5 : ℝ≥0∞) / 3) (volume : Measure Space3)) (v : V) : toL53 T hT v =ᵐ[volume] T v :=
  (hT v).coeFn_toLp

theorem norm_toL53 {V : Type*} [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] L2Scalar)
    (hT : ∀ v, MemLp (T v) ((5 : ℝ≥0∞) / 3) (volume : Measure Space3)) (v : V) :
    ‖toL53 T hT v‖ = (eLpNorm (T v) ((5 : ℝ≥0∞) / 3) volume).toReal := Lp.norm_toLp _ (hT v)

/-- The inclusion of `L² ∩ L^{5/3}` in `L^{5/3}`. -/
noncomputable def interIncl : interSubmodule →ₗ[ℝ] L53Scalar := toL53 interSubmodule.subtype fun v => mem_interSubmodule.1 v.2

theorem denseRange_interIncl : DenseRange interIncl := by
  intro f
  obtain ⟨s, hs, -, hlim⟩ := exists_simple_approx (Lp.memLp f)
  have hmem : ∀ n, (hs n 2).toLp ∈ interSubmodule := fun n => (hs n _).ae_eq (hs n 2).coeFn_toLp.symm
  refine mem_closure_of_tendsto (f := fun n => interIncl ⟨(hs n 2).toLp, hmem n⟩) (b := atTop) ?_
    (Eventually.of_forall fun n => Set.mem_range_self _)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine hlim.congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [toL53_ae interSubmodule.subtype (fun v => mem_interSubmodule.1 v.2) ⟨(hs n 2).toLp, hmem n⟩, (hs n 2).coeFn_toLp] with x hx hx2
  simp only [Pi.sub_apply]
  rw [interIncl, hx, Submodule.subtype_apply, hx2]

/-- `A` is bounded for the norm of `L^{5/3}` on `L² ∩ L^{5/3}`. -/
def IsBounded53 (A : L2Scalar →L[ℝ] L2Scalar) (B : ℝ) : Prop := 0 < B ∧ ∀ f : L2Scalar,
  MemLp f ((5 : ℝ≥0∞) / 3) (volume : Measure Space3) →
    eLpNorm (A f) ((5 : ℝ≥0∞) / 3) volume ≤ ENNReal.ofReal B * eLpNorm f ((5 : ℝ≥0∞) / 3) volume

theorem IsBounded53.memLp {A : L2Scalar →L[ℝ] L2Scalar} {B : ℝ} (hA : IsBounded53 A B) {f : L2Scalar}
    (hf : MemLp f ((5 : ℝ≥0∞) / 3) (volume : Measure Space3)) : MemLp (A f) ((5 : ℝ≥0∞) / 3) (volume : Measure Space3) :=
  memLp_iff.2 ((hA.2 f hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top))

theorem IsBounded53.comp {A A' : L2Scalar →L[ℝ] L2Scalar} {B B' : ℝ} (hA : IsBounded53 A B) (hA' : IsBounded53 A' B') :
    IsBounded53 (A.comp A') (B * B') := by
  refine ⟨mul_pos hA.1 hA'.1, fun f hf => ?_⟩
  calc eLpNorm (A (A' f)) ((5 : ℝ≥0∞) / 3) volume
      ≤ ENNReal.ofReal B * eLpNorm (A' f) ((5 : ℝ≥0∞) / 3) volume := hA.2 _ (hA'.memLp hf)
    _ ≤ ENNReal.ofReal B * (ENNReal.ofReal B' * eLpNorm f ((5 : ℝ≥0∞) / 3) volume) := by gcongr; exact hA'.2 f hf
    _ = _ := by rw [ENNReal.ofReal_mul hA.1.le, mul_assoc]

/-- The bounded extension to `L^{5/3}`. -/
theorem exists_extend53 {A : L2Scalar →L[ℝ] L2Scalar} {B : ℝ} (hA : IsBounded53 A B) :
    ∃ S : L53Scalar →L[ℝ] L53Scalar, (∀ h, ‖S h‖ ≤ B * ‖h‖) ∧
      ∀ (f : L2Scalar) (h : L53Scalar), h =ᵐ[volume] f → S h =ᵐ[volume] A f := by
  set T : interSubmodule →ₗ[ℝ] L53Scalar := toL53 (A.toLinearMap.comp interSubmodule.subtype) (fun v => hA.memLp (mem_interSubmodule.1 v.2)) with hT
  have hnorm : ∀ v, ‖T v‖ ≤ B * ‖interIncl v‖ := by
    intro v
    rw [hT, interIncl, norm_toL53, norm_toL53]
    have h1 := hA.2 v.1 v.2
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top v.2.eLpNorm_ne_top) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA.1.le] at h2
  refine ⟨T.extendOfNorm interIncl, fun h => LinearMap.norm_extendOfNorm_apply_le denseRange_interIncl B hnorm h, fun f h hfh => ?_⟩
  have hf : f ∈ interSubmodule := (Lp.memLp h).ae_eq hfh
  have h1 : h = interIncl ⟨f, hf⟩ := by
    apply Lp.ext
    exact hfh.trans (toL53_ae interSubmodule.subtype (fun v => mem_interSubmodule.1 v.2) ⟨f, hf⟩).symm
  rw [h1, LinearMap.extendOfNorm_eq denseRange_interIncl ⟨B, hnorm⟩]
  exact toL53_ae (A.toLinearMap.comp interSubmodule.subtype) (fun v => hA.memLp (mem_interSubmodule.1 v.2)) ⟨f, hf⟩

/-- The operator on functions in `L² + L^{5/3}`. -/
theorem exists_sum_operator {A : L2Scalar →L[ℝ] L2Scalar} {B : ℝ} (hA : IsBounded53 A B) :
    ∃ (S : L53Scalar →L[ℝ] L53Scalar) (P : (Space3 → ℝ) → Space3 → ℝ), (∀ h, ‖S h‖ ≤ B * ‖h‖) ∧
      (∀ (f : L2Scalar) (h : L53Scalar), h =ᵐ[volume] f → S h =ᵐ[volume] A f) ∧
      ∀ (f : Space3 → ℝ) (f₁ : L2Scalar) (f₂ : L53Scalar), (f =ᵐ[volume] fun x => f₁ x + f₂ x) →
        P f =ᵐ[volume] fun x => A f₁ x + S f₂ x := by
  classical
  obtain ⟨S, hS, hSA⟩ := exists_extend53 hA
  refine ⟨S, fun f => if h : ∃ (q : L2Scalar × L53Scalar), f =ᵐ[volume] fun x => q.1 x + q.2 x
    then fun x => A h.choose.1 x + S h.choose.2 x else 0, hS, hSA, fun f f₁ f₂ hf => ?_⟩
  have h : ∃ (q : L2Scalar × L53Scalar), f =ᵐ[volume] fun x => q.1 x + q.2 x := ⟨(f₁, f₂), hf⟩
  simp only [dite_eq_left h]
  set g₁ := h.choose.1
  set g₂ := h.choose.2
  have hg : f =ᵐ[volume] fun x => g₁ x + g₂ x := h.choose_spec
  have h1 : ((f₂ - g₂ : L53Scalar) : Space3 → ℝ) =ᵐ[volume] ((g₁ - f₁ : L2Scalar) : Space3 → ℝ) := by
    filter_upwards [hf, hg, Lp.coeFn_sub f₂ g₂, Lp.coeFn_sub g₁ f₁] with x h1 h2 h3 h4
    rw [h3, h4, Pi.sub_apply, Pi.sub_apply]
    linarith
  have h2 := hSA _ _ h1
  rw [map_sub, map_sub] at h2
  filter_upwards [h2, Lp.coeFn_sub (S f₂) (S g₂), Lp.coeFn_sub (A g₁) (A f₁)] with x h2 h3 h4
  rw [h3, h4, Pi.sub_apply, Pi.sub_apply] at h2
  linarith

end NavierStokesPrevalence.RieszPressure
