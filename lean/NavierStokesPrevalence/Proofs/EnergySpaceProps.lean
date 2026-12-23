-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.EnergySpace
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! ## Completeness of `H = L²_σ(ℝ³)`, Translation Properties, and Cube Measure -/

/-- `SolenoidalSubmodule` is a closed subspace of `L²(ℝ³; ℝ³)`. -/
lemma isClosed_solenoidalSubmodule : IsClosed (SolenoidalSubmodule : Set L2Field) := by
  have hset : (SolenoidalSubmodule : Set L2Field) =
      ⋂ (φ : { φ : Space3 → ℝ // IsSmoothCompactScalar φ }),
        { u : L2Field | ∫ x : Space3, inner ℝ (u x) (gradScalar φ.1 x) = 0 } := by
    ext u
    simp [SolenoidalSubmodule, IsWeaklyDivFree]
  rw [hset]
  refine isClosed_iInter fun φ => ?_
  have hg : MemLp (gradScalar φ.1) 2 (volume : Measure Space3) :=
    (continuous_gradScalar_of_smooth φ.2.1).memLp_of_hasCompactSupport
      (hasCompactSupport_gradScalar φ.2)
  let gLp : L2Field := hg.toLp (gradScalar φ.1)
  have hfn : ∀ u : L2Field, ∫ x : Space3, inner ℝ (u x) (gradScalar φ.1 x) = inner ℝ u gLp := by
    intro u
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
  rw [show { u : L2Field | ∫ x : Space3, inner ℝ (u x) (gradScalar φ.1 x) = 0 } =
      (fun u : L2Field => inner ℝ u gLp) ⁻¹' {0} by ext u; simp [hfn u]]
  exact isClosed_singleton.preimage (continuous_id.inner continuous_const)

/-- `H = L²_σ(ℝ³)` is a complete metric (Hilbert) space. -/
instance instCompleteSpaceEnergySpace : CompleteSpace EnergySpace :=
  isClosed_solenoidalSubmodule.completeSpace_coe

/-- `tauL2 x` agrees with `Lp.compMeasurePreserving` for right subtraction by `x`. -/
lemma tauL2_eq_compMeasurePreserving (x : Space3) (u : L2Field) :
    tauL2 x u = Lp.compMeasurePreserving (fun y : Space3 => y - x)
      (measurePreserving_sub_right volume x) u := by
  apply Lp.ext
  filter_upwards [tauL2_ae x u,
    Lp.coeFn_compMeasurePreserving u (measurePreserving_sub_right volume x)] with y hy1 hy2
  exact hy1.trans hy2.symm

/-- Spatial translation `tauL2 x` preserves the `L²` norm. -/
lemma norm_tauL2 (x : Space3) (u : L2Field) : ‖tauL2 x u‖ = ‖u‖ := by
  rw [tauL2_eq_compMeasurePreserving]
  exact Lp.norm_compMeasurePreserving u (measurePreserving_sub_right volume x)

/-- Spatial translation `tauH x` preserves the norm in `H`. -/
lemma norm_tauH (x : Space3) (ψ : EnergySpace) : ‖tauH x ψ‖ = ‖ψ‖ :=
  norm_tauL2 x ψ.1

/-- `tauL2 0 u = u`. -/
lemma tauL2_zero (u : L2Field) : tauL2 0 u = u := by
  apply Lp.ext
  filter_upwards [tauL2_ae 0 u] with y hy
  simpa using hy

/-- `tauH 0 ψ = ψ`. -/
lemma tauH_zero (ψ : EnergySpace) : tauH 0 ψ = ψ :=
  Subtype.ext (tauL2_zero ψ.1)

/-- `tauL2 (x + y) u = tauL2 x (tauL2 y u)`. -/
lemma tauL2_add_shift (x y : Space3) (u : L2Field) :
    tauL2 (x + y) u = tauL2 x (tauL2 y u) := by
  apply Lp.ext
  have hmp : MeasurePreserving (fun z : Space3 => z - x) volume volume :=
    measurePreserving_sub_right volume x
  have hcomp : (fun z : Space3 => (tauL2 y u : Space3 → Space3) (z - x)) =ᵐ[volume]
      (fun z : Space3 => u ((z - x) - y)) :=
    hmp.quasiMeasurePreserving.ae_eq_comp (tauL2_ae y u)
  filter_upwards [tauL2_ae (x + y) u, tauL2_ae x (tauL2 y u), hcomp] with z hz1 hz2 hz3
  rw [hz1, hz2, hz3, sub_sub, add_comm x y]

/-- `tauH (x + y) ψ = tauH x (tauH y ψ)`. -/
lemma tauH_add_shift (x y : Space3) (ψ : EnergySpace) :
    tauH (x + y) ψ = tauH x (tauH y ψ) :=
  Subtype.ext (tauL2_add_shift x y ψ.1)

/-- `tauL2 x` is additive in the velocity field. -/
lemma tauL2_add (x : Space3) (u v : L2Field) :
    tauL2 x (u + v) = tauL2 x u + tauL2 x v := by
  rw [tauL2_eq_compMeasurePreserving, tauL2_eq_compMeasurePreserving,
    tauL2_eq_compMeasurePreserving]
  exact (Lp.compMeasurePreservingₗᵢ (E := Space3) (p := 2) (𝕜 := ℝ)
    (fun y : Space3 => y - x) (measurePreserving_sub_right volume x)).map_add u v

/-- `tauH x` is additive in the velocity field. -/
lemma tauH_add (x : Space3) (u v : EnergySpace) :
    tauH x (u + v) = tauH x u + tauH x v :=
  Subtype.ext (tauL2_add x u.1 v.1)

/-- `tauH x` preserves finite sums. -/
lemma tauH_sum {ι : Type*} (s : Finset ι) (x : Space3) (f : ι → EnergySpace) :
    tauH x (∑ i ∈ s, f i) = ∑ i ∈ s, tauH x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      apply Subtype.ext
      change tauL2 x (0 : L2Field) = 0
      rw [tauL2_eq_compMeasurePreserving]
      exact (Lp.compMeasurePreservingₗᵢ (E := Space3) (p := 2) (𝕜 := ℝ)
        (fun y : Space3 => y - x) (measurePreserving_sub_right volume x)).map_zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, tauH_add, ih, Finset.sum_insert ha]

/-- `tauH x` preserves infinite sums of summable series in `H`. -/
lemma tauH_tsum {ι : Type*} (x : Space3) {f : ι → EnergySpace} (hf : Summable f) :
    tauH x (∑' i, f i) = ∑' i, tauH x (f i) := by
  have hcont : Continuous (fun u : EnergySpace => tauH x u) := by
    refine Continuous.subtype_mk ?_ _
    have hlin : Continuous (fun u : L2Field => tauL2 x u) := by
      have h := (Lp.compMeasurePreservingₗᵢ (E := Space3) (p := 2) (𝕜 := ℝ)
        (fun y : Space3 => y - x) (measurePreserving_sub_right volume x)).continuous
      exact h.congr fun u => (tauL2_eq_compMeasurePreserving x u).symm
    exact hlin.comp continuous_subtype_val
  have hsum : HasSum (fun i => tauH x (f i)) (tauH x (∑' i, f i)) := by
    rw [HasSum]
    have hcomp := (hcont.tendsto (∑' i, f i)).comp hf.hasSum
    exact hcomp.congr fun s => tauH_sum s x f
  exact hsum.tsum_eq.symm

/-- Continuity of spatial translation `x ↦ τ_x u` in `L²(ℝ³; ℝ³)`. -/
lemma continuous_tauL2 (u : L2Field) : Continuous (fun x : Space3 => tauL2 x u) := by
  let g : Space3 → C(Space3, Space3) := fun x =>
    ⟨fun y => y - x, continuous_id.sub continuous_const⟩
  have hg : Continuous g :=
    ContinuousMap.continuous_of_continuous_uncurry g (continuous_snd.sub continuous_fst)
  have hgm : ∀ x : Space3, MeasurePreserving (g x) volume volume := fun x =>
    measurePreserving_sub_right volume x
  have hcont : Continuous (fun x : Space3 => Lp.compMeasurePreserving (g x) (hgm x) u) :=
    Continuous.compMeasurePreservingLp continuous_const hg hgm (by norm_num)
  refine hcont.congr fun x => ?_
  exact (tauL2_eq_compMeasurePreserving x u).symm

/-- Continuity of spatial translation `x ↦ τ_x ψ` in `H = L²_σ(ℝ³)`. -/
lemma continuous_tauH (ψ : EnergySpace) : Continuous (fun x : Space3 => tauH x ψ) :=
  (continuous_tauL2 ψ.1).subtype_mk _

/-- `unitCube3 = [0, 1]³` is compact in `ℝ³`. -/
lemma isCompact_unitCube3 : IsCompact unitCube3 := by
  let e : Space3 ≃ₜ (Fin 3 → ℝ) := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph
  have hpre : unitCube3 = e ⁻¹' (Set.pi Set.univ fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) := by
    ext x
    simp [unitCube3, e, Set.mem_Icc, Pi.le_def, forall_and]
  rw [hpre, e.isCompact_preimage]
  exact isCompact_univ_pi fun _ => isCompact_Icc

/-- `unitCube3 = [0, 1]³` is measurable in `ℝ³`. -/
lemma measurableSet_unitCube3 : MeasurableSet unitCube3 :=
  isCompact_unitCube3.measurableSet

/-- Lebesgue measure of `unitCube3 = [0, 1]³` equals `1`. -/
lemma volume_unitCube3 : volume unitCube3 = 1 := by
  have hmp : MeasurePreserving (@WithLp.toLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  have hpre : (@WithLp.toLp 2 (Fin 3 → ℝ)) ⁻¹' unitCube3 =
      Set.pi Set.univ fun _ : Fin 3 => Set.Icc (0 : ℝ) 1 := by
    ext x
    simp [unitCube3, Set.mem_Icc, Pi.le_def, forall_and]
  rw [← hmp.measure_preimage measurableSet_unitCube3.nullMeasurableSet, hpre]
  rw [show (volume : Measure (Fin 3 → ℝ)) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) from rfl,
    Measure.pi_pi]
  simp [Real.volume_Icc]

/-- The pushforward `translationCubeMeasure ψ` is a compactly supported Borel probability measure on `H`. -/
lemma isCompactlySupportedProb_translationCubeMeasure (ψ : EnergySpace) :
    IsCompactlySupportedProb (translationCubeMeasure ψ) := by
  have hcont : Continuous (fun x : Space3 => tauH x ψ) := continuous_tauH ψ
  have hmeas : AEMeasurable (fun x : Space3 => tauH x ψ) (volume.restrict unitCube3) :=
    hcont.measurable.aemeasurable
  refine ⟨?_, ?_⟩
  · constructor
    rw [translationCubeMeasure, Measure.map_apply_of_aemeasurable hmeas MeasurableSet.univ]
    simp [volume_unitCube3]
  · refine ⟨(fun x : Space3 => tauH x ψ) '' unitCube3,
      isCompact_unitCube3.image hcont, ?_⟩
    have hclosed : IsClosed ((fun x : Space3 => tauH x ψ) '' unitCube3) :=
      (isCompact_unitCube3.image hcont).isClosed
    rw [translationCubeMeasure,
      Measure.map_apply_of_aemeasurable hmeas hclosed.measurableSet.compl]
    rw [Measure.restrict_apply (hclosed.measurableSet.compl.preimage hcont.measurable)]
    have hempty : ((fun x : Space3 => tauH x ψ) ⁻¹' ((fun x : Space3 => tauH x ψ) '' unitCube3)ᶜ) ∩
        unitCube3 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_image,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hnot hx
      exact hnot ⟨x, hx, rfl⟩
    rw [hempty, measure_empty]

end NavierStokesPrevalence
