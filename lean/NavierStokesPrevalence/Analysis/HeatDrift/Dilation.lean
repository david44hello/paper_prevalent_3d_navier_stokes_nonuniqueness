-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.Fourier
public import NavierStokesPrevalence.Analysis.HeatDrift.Abstract
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.HeatDrift

open scoped BigOperators ContDiff ENNReal ComplexConjugate
open MeasureTheory Filter Topology

/-! # The dilations `f ↦ c f(c ·)` on `L²(ℝ³)` -/

section Dil

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem finrank_space3 : Module.finrank ℝ Space3 = 3 := by simp

theorem ae_comp_smul {c : ℝ} (hc : c ≠ 0) {P : Space3 → Prop} (h : ∀ᵐ x : Space3, P x) :
    ∀ᵐ x : Space3, P (c • x) :=
  (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hc).ae h

theorem memLp_dil (c : ℝ) (f : Lp E 2 (volume : Measure Space3)) :
    MemLp (fun x : Space3 => c • f (c • x)) 2 (volume : Measure Space3) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · refine MemLp.const_smul ?_ c
    have hmap := Measure.map_addHaar_smul (volume : Measure Space3) hc
    have hf : MemLp f 2 (Measure.map (fun x : Space3 => c • x) volume) := by
      rw [hmap]
      exact (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top
    exact (memLp_map_measure_iff hf.aestronglyMeasurable (measurable_const_smul c).aemeasurable).1 hf

theorem norm_sq_toLp_dil (c : ℝ) (f : Lp E 2 (volume : Measure Space3)) :
    ‖(memLp_dil c f).toLp _‖ ^ 2 = |c|⁻¹ * ‖f‖ ^ 2 := by
  rw [norm_sq_Lp_two, norm_sq_Lp_two]
  have h1 : ∫ x : Space3, ‖(memLp_dil c f).toLp _ x‖ ^ 2 = ∫ x : Space3, c ^ 2 * ‖f (c • x)‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_dil c f).coeFn_toLp] with x hx
    rw [hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [h1, integral_const_mul, Measure.integral_comp_smul volume (fun x : Space3 => ‖f x‖ ^ 2) c, finrank_space3,
    smul_eq_mul, ← mul_assoc]
  congr 1
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hc' : 0 < |c| := abs_pos.2 hc
    rw [abs_inv, abs_pow, ← sq_abs c]
    field_simp

/-- The dilation `(dil c f)(x) = c f(c x)`. -/
noncomputable def dil (c : ℝ) : Lp E 2 (volume : Measure Space3) →L[ℝ] Lp E 2 (volume : Measure Space3) :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_dil c f).toLp _
      map_add' := fun f g => by
        rcases eq_or_ne c 0 with rfl | hc
        · refine Lp.ext ?_
          filter_upwards [(memLp_dil 0 (f + g)).coeFn_toLp, (memLp_dil 0 f).coeFn_toLp, (memLp_dil 0 g).coeFn_toLp,
            Lp.coeFn_add ((memLp_dil 0 f).toLp _) ((memLp_dil 0 g).toLp _)] with x h1 h2 h3 h4
          rw [h1, h4, Pi.add_apply, h2, h3]; module
        · refine Lp.ext ?_
          filter_upwards [(memLp_dil c (f + g)).coeFn_toLp, (memLp_dil c f).coeFn_toLp, (memLp_dil c g).coeFn_toLp,
            Lp.coeFn_add ((memLp_dil c f).toLp _) ((memLp_dil c g).toLp _),
            ae_comp_smul hc (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
          rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, smul_add]
      map_smul' := fun a f => by
        rcases eq_or_ne c 0 with rfl | hc
        · refine Lp.ext ?_
          filter_upwards [(memLp_dil 0 (a • f)).coeFn_toLp, (memLp_dil 0 f).coeFn_toLp,
            Lp.coeFn_smul a ((memLp_dil 0 f).toLp _)] with x h1 h2 h4
          simp only [RingHom.id_apply]
          rw [h1, h4, Pi.smul_apply, h2]; module
        · refine Lp.ext ?_
          filter_upwards [(memLp_dil c (a • f)).coeFn_toLp, (memLp_dil c f).coeFn_toLp,
            Lp.coeFn_smul a ((memLp_dil c f).toLp _), ae_comp_smul hc (Lp.coeFn_smul a f)] with x h1 h2 h4 h5
          simp only [RingHom.id_apply]
          rw [h1, h4, Pi.smul_apply, h2, h5, Pi.smul_apply, smul_comm] }
    (Real.sqrt |c|⁻¹) (fun f => by
      refine le_of_eq ?_
      change ‖(memLp_dil c f).toLp _‖ = _
      rw [← Real.sqrt_sq (norm_nonneg ((memLp_dil c f).toLp _)), norm_sq_toLp_dil,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)])

theorem dil_ae (c : ℝ) (f : Lp E 2 (volume : Measure Space3)) :
    dil c f =ᵐ[volume] fun x : Space3 => c • f (c • x) := (memLp_dil c f).coeFn_toLp

theorem norm_dil_apply (c : ℝ) (f : Lp E 2 (volume : Measure Space3)) : ‖dil c f‖ = Real.sqrt |c|⁻¹ * ‖f‖ := by
  change ‖(memLp_dil c f).toLp _‖ = _
  rw [← Real.sqrt_sq (norm_nonneg ((memLp_dil c f).toLp _)), norm_sq_toLp_dil,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

theorem norm_dil_le (c : ℝ) : ‖(dil c : Lp E 2 (volume : Measure Space3) →L[ℝ] _)‖ ≤ Real.sqrt |c|⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f => (norm_dil_apply c f).le

theorem dil_dil {a : ℝ} (ha : a ≠ 0) (b : ℝ) (f : Lp E 2 (volume : Measure Space3)) :
    dil a (dil b f) = dil (a * b) f := by
  refine Lp.ext ?_
  filter_upwards [dil_ae a (dil b f), ae_comp_smul ha (dil_ae b f), dil_ae (a * b) f] with x h1 h2 h3
  rw [h1, h2, h3, smul_smul, smul_smul, mul_comm b a]

theorem dil_one (f : Lp E 2 (volume : Measure Space3)) : dil 1 f = f := by
  refine Lp.ext ?_
  filter_upwards [dil_ae 1 f] with x h1
  rw [h1, one_smul, one_smul]

theorem dense_compactSupport : Dense {f : Lp E 2 (volume : Measure Space3) | ∃ g : Space3 → E,
    Continuous g ∧ HasCompactSupport g ∧ f =ᵐ[volume] g} := by
  intro f
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedEBall).2 fun ε hε => ?_
  obtain ⟨g, hgs, hg, hgc, hgm⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε.ne'
  refine ⟨hgm.toLp g, ⟨g, hgc, hgs, hgm.coeFn_toLp⟩, ?_⟩
  rw [Metric.mem_closedEBall, edist_comm, Lp.edist_def]
  refine le_of_eq_of_le (eLpNorm_congr_ae ?_) hg
  filter_upwards [hgm.coeFn_toLp] with x hx
  simp [hx]

/-- Dilations are strongly continuous. -/
theorem tendsto_dil {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {c : ι → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc : Tendsto c l (𝓝 c₀)) (f : Lp E 2 (volume : Measure Space3)) :
    Tendsto (fun j => dil (c j) f) l (𝓝 (dil c₀ f)) := by
  have hlow : ∀ᶠ j in l, c₀ / 2 < c j := hc.eventually_const_lt (by linarith)
  have hup : ∀ᶠ j in l, c j < 2 * c₀ := hc.eventually_lt_const (by linarith)
  refine tendsto_clm_of_dense (M := Real.sqrt (c₀ / 2)⁻¹) ?_ dense_compactSupport ?_ f
  · filter_upwards [hlow] with j hj
    refine (norm_dil_le _).trans (Real.sqrt_le_sqrt ?_)
    rw [abs_of_pos (by linarith)]
    exact inv_anti₀ (by positivity) hj.le
  · rintro f ⟨g, hgc, hgs, hfg⟩
    obtain ⟨M, hM⟩ := hgs.exists_bound_of_continuous hgc
    obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ x : Space3, R < ‖x‖ → g x = 0 := by
      obtain ⟨R, hR⟩ := hgs.isCompact.isBounded.subset_closedBall (0 : Space3)
      refine ⟨max R 1, by positivity, fun x hx => image_eq_zero_of_notMem_tsupport fun hx' => ?_⟩
      have := hR hx'
      rw [mem_closedBall_zero_iff] at this
      exact absurd (lt_of_le_of_lt (le_max_left R 1) hx) (not_lt.2 this)
    have hMnn : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    set B : Set Space3 := Metric.closedBall 0 (2 * R / c₀) with hB
    have hBfin : (volume : Measure Space3) B ≠ ⊤ := (isCompact_closedBall (0 : Space3) (2 * R / c₀)).measure_lt_top.ne
    have hdom : ∀ b : ℝ, c₀ / 2 < b → b < 2 * c₀ → ∀ x : Space3, ‖b • g (b • x)‖ ≤ B.indicator (fun _ => 2 * c₀ * M) x := by
      intro b hb1 hb2 x
      have hbpos : 0 < b := by linarith
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx, norm_smul, Real.norm_of_nonneg hbpos.le]
        exact mul_le_mul hb2.le (hM _) (norm_nonneg _) (by positivity)
      · rw [Set.indicator_of_notMem hx, hR, smul_zero, norm_zero]
        rw [hB, mem_closedBall_zero_iff, not_le] at hx
        rw [norm_smul, Real.norm_of_nonneg hbpos.le]
        calc R = c₀ / 2 * (2 * R / c₀) := by field_simp
          _ < b * ‖x‖ := by gcongr
    refine tendsto_Lp_two_of_dominated (g := B.indicator fun _ => 2 * c₀ * M) (G := fun j x => c j • g (c j • x))
      (G₀ := fun x => c₀ • g (c₀ • x)) ?_ ?_ ?_ ?_ ?_ ?_
    · exact memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet _
        (Or.inr hBfin)
    · filter_upwards [hlow] with j h1
      filter_upwards [dil_ae (c j) f, ae_comp_smul (show c j ≠ 0 by linarith) hfg] with x h3 h4
      rw [h3, h4]
    · filter_upwards [dil_ae c₀ f, ae_comp_smul hc₀.ne' hfg] with x h3 h4
      rw [h3, h4]
    · filter_upwards [hlow, hup] with j h1 h2
      exact Eventually.of_forall fun x => hdom _ h1 h2 x
    · exact Eventually.of_forall fun x => hdom _ (by linarith) (by linarith) x
    · exact Eventually.of_forall fun x => hc.smul ((hgc.tendsto _).comp (hc.smul_const x))

end Dil

/-! ## Dilations and multipliers -/

theorem isSymbol_comp_smul {m : Space3 → ℂ} {B : ℝ} (hm : IsSymbol m B) (c : ℝ) : IsSymbol (fun ξ => m (c • ξ)) B where
  measurable := hm.measurable.comp (measurable_const_smul c)
  bound ξ := hm.bound _
  herm ξ := by rw [smul_neg, hm.herm]

theorem isSymbol_mul {m n : Space3 → ℂ} {B B' : ℝ} (hm : IsSymbol m B) (hn : IsSymbol n B') :
    IsSymbol (fun ξ => m ξ * n ξ) (B * B') where
  measurable := hm.measurable.mul hn.measurable
  bound ξ := by
    rw [norm_mul]
    exact mul_le_mul (hm.bound ξ) (hn.bound ξ) (norm_nonneg _) ((norm_nonneg _).trans (hm.bound ξ))
  herm ξ := by rw [hm.herm, hn.herm, map_mul]

theorem hatL2_dil {c : ℝ} (hc : 0 < c) (f : L2Scalar) :
    hatL2 (dil c f) =ᵐ[volume] fun ξ => ((c ^ 2)⁻¹ : ℝ) * hatL2 f (c⁻¹ • ξ) := by
  have hg : ((c⁻¹ • dil c f : L2Scalar) : Space3 → ℝ) =ᵐ[volume] fun x => f (c • x) := by
    filter_upwards [Lp.coeFn_smul c⁻¹ (dil c f), dil_ae c f] with x h1 h2
    rw [h1, Pi.smul_apply, h2, inv_smul_smul₀ hc.ne']
  have h1 := hatL2_dilate c hc f _ hg
  have h2 : hatL2 (dil c f) = (c : ℂ) • hatL2 (c⁻¹ • dil c f) := by rw [← hatL2_smul, smul_inv_smul₀ hc.ne']
  rw [h2]
  filter_upwards [h1, Lp.coeFn_smul (c : ℂ) (hatL2 (c⁻¹ • dil c f))] with ξ h3 h4
  rw [h4, Pi.smul_apply, h3, smul_eq_mul, ← mul_assoc]
  congr 1
  push_cast
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp

/-- A multiplier after a dilation is a dilation after the rescaled multiplier. -/
theorem mult_dil {m : Space3 → ℂ} {B : ℝ} (hm : IsSymbol m B) {c : ℝ} (hc : 0 < c) (f : L2Scalar) :
    mult m (dil c f) = dil c (mult (fun ξ => m (c • ξ)) f) := by
  refine hatL2_injective (Lp.ext ?_)
  filter_upwards [hatL2_mult hm (dil c f), hatL2_dil hc f, hatL2_dil hc (mult (fun ξ => m (c • ξ)) f),
    ae_comp_smul (inv_ne_zero hc.ne') (hatL2_mult (isSymbol_comp_smul hm c) f)] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_inv_smul₀ hc.ne']
  ring

theorem compL2_dil (i : Fin 3) {c : ℝ} (hc : c ≠ 0) (u : L2Field) : compL2 i (dil c u) = dil c (compL2 i u) := by
  refine Lp.ext ?_
  filter_upwards [compL2_ae i (dil c u), dil_ae c u, dil_ae c (compL2 i u), ae_comp_smul hc (compL2_ae i u)]
    with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, PiLp.smul_apply]

end NavierStokesPrevalence.HeatDrift
