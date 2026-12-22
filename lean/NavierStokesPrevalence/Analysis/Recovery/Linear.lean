-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Recovery.Tests
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.Recovery

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Linearity of the forced heat equation -/

/-- The space-time measure on `(σ, S) × ℝ³`. -/
noncomputable abbrev stripMeasure (σ S : ℝ) : Measure (ℝ × Space3) :=
  (volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)

/-- The integrand of the forced heat equation, with the derivatives of the test written as joint derivatives. -/
noncomputable def heatIntegrand (G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (z : ℝ → Space3 → Space3)
    (η : ℝ × Space3 → Space3) (tx : ℝ × Space3) : ℝ :=
  -inner ℝ (z tx.1 tx.2) (heatAdj η tx) - ∑ i : Fin 3, ∑ k : Fin 3, G tx.1 tx.2 i k * jointDeriv k (fun q => η q i) tx

lemma heatIntegrand_eq (G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (z : ℝ → Space3 → Space3) {η : ℝ × Space3 → Space3}
    (hη : ContDiff ℝ ∞ η) (s : ℝ) (y : Space3) :
    (-inner ℝ (z s y) (timeDerivVec η s y + laplacianVec (fun x => η (s, x)) y) - ∑ i : Fin 3, ∑ k : Fin 3,
      G s y i k * partialDerivScalar k (fun x => η (s, x) i) y) = heatIntegrand G z η (s, y) := by
  unfold heatIntegrand
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [partialDerivScalar_slice (contDiff_comp_apply hη i)]

lemma heatIntegrand_eq_zero (G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (z : ℝ → Space3 → Space3) {η : ℝ × Space3 → Space3}
    (hη : ContDiff ℝ ∞ η) {tx : ℝ × Space3} (htx : tx ∉ tsupport η) : heatIntegrand G z η tx = 0 := by
  simp [heatIntegrand, heatAdj_eq_zero hη htx, jointDeriv_comp_eq_zero _ _ htx]

/-- The weak equation with the integrand in joint form. -/
lemma _root_.NavierStokesPrevalence.SatisfiesForcedHeatEq.weakJoint {σ S : ℝ} {G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ} {z : ℝ → Space3 → Space3}
    (h : SatisfiesForcedHeatEq σ S G z) {η : ℝ × Space3 → Space3} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    (hsub : tsupport η ⊆ Set.Ioo σ S ×ˢ (Set.univ : Set Space3))
    (hdiv : ∀ s : ℝ, ∀ y : Space3, divVec (fun x => η (s, x)) y = 0) :
    ∫ s in Set.Ioo σ S, ∫ y : Space3, heatIntegrand G z η (s, y) = 0 := by
  have h3 := h.2.2 η hη hs hsub hdiv
  simp_rw [heatIntegrand_eq G z hη] at h3
  exact h3

lemma _root_.NavierStokesPrevalence.SatisfiesForcedHeatEq.ofWeakJoint {σ S : ℝ} {G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ} {z : ℝ → Space3 → Space3}
    (h1 : ∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R → MemLp (z s) 2 (volume.restrict (Metric.ball (0 : Space3) R)))
    (h2 : ∀ s ∈ Set.Icc σ S, ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ →
      ∫ y : Space3, inner ℝ (z s y) (gradScalar φ y) = 0)
    (h3 : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioo σ S ×ˢ (Set.univ : Set Space3) →
      (∀ s : ℝ, ∀ y : Space3, divVec (fun x => η (s, x)) y = 0) →
      ∫ s in Set.Ioo σ S, ∫ y : Space3, heatIntegrand G z η (s, y) = 0) :
    SatisfiesForcedHeatEq σ S G z := by
  refine ⟨h1, h2, fun η hη hs hsub hdiv => ?_⟩
  simp_rw [heatIntegrand_eq G z hη]
  exact h3 η hη hs hsub hdiv

/-- The equation sees only the classes of `G` and `z` on each time slice. -/
lemma _root_.NavierStokesPrevalence.SatisfiesForcedHeatEq.congrSlices {σ S : ℝ} {G G' : ℝ → Space3 → Fin 3 → Fin 3 → ℝ} {z z' : ℝ → Space3 → Space3}
    (h : SatisfiesForcedHeatEq σ S G z) (hz : ∀ s ∈ Set.Icc σ S, z s =ᵐ[volume] z' s)
    (hG : ∀ s ∈ Set.Ioo σ S, G s =ᵐ[volume] G' s) : SatisfiesForcedHeatEq σ S G' z' := by
  refine .ofWeakJoint (fun s hs R hR => (h.1 s hs R hR).ae_eq (ae_restrict_of_ae (hz s hs))) ?_ ?_
  · intro s hs φ hφ
    rw [← h.2.1 s hs φ hφ]
    refine integral_congr_ae ?_
    filter_upwards [hz s hs] with y hy
    rw [hy]
  · intro η hη hsupp hsub hdiv
    rw [← h.weakJoint hη hsupp hsub hdiv]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    refine integral_congr_ae ?_
    filter_upwards [hz s (Set.Ioo_subset_Icc_self hs), hG s hs] with y hy hy'
    simp [heatIntegrand, hy, hy']

/-- Restriction to a later starting time. -/
lemma _root_.NavierStokesPrevalence.SatisfiesForcedHeatEq.restrictLeft {σ r S : ℝ} {G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ} {z : ℝ → Space3 → Space3}
    (h : SatisfiesForcedHeatEq σ S G z) (hr : σ ≤ r) : SatisfiesForcedHeatEq r S G z := by
  have hIcc : Set.Icc r S ⊆ Set.Icc σ S := Set.Icc_subset_Icc_left hr
  have hIoo : Set.Ioo r S ⊆ Set.Ioo σ S := Set.Ioo_subset_Ioo_left hr
  refine .ofWeakJoint (fun s hs => h.1 s (hIcc hs)) (fun s hs => h.2.1 s (hIcc hs)) ?_
  intro η hη hsupp hsub hdiv
  rw [← h.weakJoint hη hsupp (hsub.trans (Set.prod_mono hIoo subset_rfl)) hdiv]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hIoo fun s hs => ?_).symm
  have : ∀ y : Space3, heatIntegrand G z η (s, y) = 0 := fun y =>
    heatIntegrand_eq_zero G z hη fun hmem => hs.2 (hsub hmem).1
  simp [this]

/-! ## Joint integrability -/

/-- A jointly measurable field, square integrable on `(σ, S) × B_R` for every `R`. -/
def LocStrip (σ S : ℝ) (z : ℝ → Space3 → Space3) : Prop :=
  ∀ R : ℝ, 0 < R → MemLp (fun tx : ℝ × Space3 => z tx.1 tx.2) 2
    ((volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R)))

lemma strip_restrict (σ S R : ℝ) :
    (volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R)) =
      (stripMeasure σ S).restrict ((Set.univ : Set ℝ) ×ˢ Metric.ball (0 : Space3) R) := by
  rw [stripMeasure, ← Measure.prod_restrict, Measure.restrict_univ]

/-- Joint square integrability from bounds on the slices. -/
lemma memLp_strip_of_slices {σ S : ℝ} {z : ℝ → Space3 → Space3} {ν : Measure Space3} [SFinite ν]
    (hm : AEStronglyMeasurable (fun tx : ℝ × Space3 => z tx.1 tx.2) ((volume.restrict (Set.Ioo σ S)).prod ν))
    (h1 : ∀ s ∈ Set.Icc σ S, MemLp (z s) 2 ν) {M : ℝ} (h2 : ∀ s ∈ Set.Icc σ S, ∫ y, ‖z s y‖ ^ 2 ∂ν ≤ M) :
    MemLp (fun tx : ℝ × Space3 => z tx.1 tx.2) 2 ((volume.restrict (Set.Ioo σ S)).prod ν) := by
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hm2 : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖z tx.1 tx.2‖ ^ 2)
      ((volume.restrict (Set.Ioo σ S)).prod ν) := hm.norm.pow 2
  rw [integrable_prod_iff hm2]
  constructor
  · refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
    exact (memLp_two_iff_integrable_sq_norm (h1 s (Set.Ioo_subset_Icc_self hs)).aestronglyMeasurable).1
      (h1 s (Set.Ioo_subset_Icc_self hs))
  · refine Integrable.mono' (integrable_const M) hm2.norm.integral_prod_right' ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
    have h0 : 0 ≤ ∫ y, ‖‖z s y‖ ^ 2‖ ∂ν := integral_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg h0]
    simpa using h2 s (Set.Ioo_subset_Icc_self hs)

lemma locStrip_of_slices {σ S : ℝ} {z : ℝ → Space3 → Space3}
    (hm : AEStronglyMeasurable (fun tx : ℝ × Space3 => z tx.1 tx.2) (stripMeasure σ S))
    (h1 : ∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R → MemLp (z s) 2 (volume.restrict (Metric.ball (0 : Space3) R)))
    (h2 : ∀ R : ℝ, 0 < R → ∃ M : ℝ, ∀ s ∈ Set.Icc σ S, ∫ y in Metric.ball (0 : Space3) R, ‖z s y‖ ^ 2 ≤ M) :
    LocStrip σ S z := by
  intro R hR
  obtain ⟨M, hM⟩ := h2 R hR
  refine memLp_strip_of_slices ?_ (fun s hs => h1 s hs R hR) hM
  rw [strip_restrict]
  exact hm.restrict

lemma locStrip_of_memLp {σ S : ℝ} {z : ℝ → Space3 → Space3}
    (hz : MemLp (fun tx : ℝ × Space3 => z tx.1 tx.2) 2 (stripMeasure σ S)) : LocStrip σ S z := by
  intro R _
  rw [strip_restrict]
  exact hz.restrict _

/-- Pairing with a continuous field of compact support. -/
lemma LocStrip.integrable_inner {σ S : ℝ} {z : ℝ → Space3 → Space3} (hz : LocStrip σ S z)
    {ψ : ℝ × Space3 → Space3} (hψ : Continuous ψ) (hs : HasCompactSupport ψ) :
    Integrable (fun tx : ℝ × Space3 => inner ℝ (z tx.1 tx.2) (ψ tx)) (stripMeasure σ S) := by
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ tsupport ψ ⊆ (Set.univ : Set ℝ) ×ˢ Metric.ball (0 : Space3) R := by
    obtain ⟨R, hR⟩ := (hs.isCompact.image continuous_snd).isBounded.subset_ball (0 : Space3)
    refine ⟨max R 1, by positivity, fun tx htx => ⟨trivial, ?_⟩⟩
    exact Metric.ball_subset_ball (le_max_left _ _) (hR ⟨tx, htx, rfl⟩)
  have hψ2 : MemLp ψ 2 ((volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R))) :=
    hψ.memLp_of_hasCompactSupport hs
  have hint := integrable_inner_memLp (hz R hR0) hψ2
  rw [strip_restrict] at hint
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 hint
  intro tx htx
  refine hR (subset_tsupport ψ fun h0 => htx ?_)
  simp [h0]

lemma integrable_flux {σ S : ℝ} {G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ}
    (hG : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => G tx.1 tx.2 i k) 2 (stripMeasure σ S))
    {η : ℝ × Space3 → Space3} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) :
    Integrable (fun tx : ℝ × Space3 => ∑ i : Fin 3, ∑ k : Fin 3,
      G tx.1 tx.2 i k * jointDeriv k (fun q => η q i) tx) (stripMeasure σ S) := by
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_
  have h2 : MemLp (jointDeriv k (fun q => η q i)) 2 (stripMeasure σ S) :=
    (contDiff_jointDeriv (contDiff_comp_apply hη i) k).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_jointDeriv_comp hs i k)
  exact (hG i k).integrable_mul h2

lemma integrable_heatIntegrand {σ S : ℝ} {G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ} {z : ℝ → Space3 → Space3}
    (hG : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => G tx.1 tx.2 i k) 2 (stripMeasure σ S)) (hz : LocStrip σ S z)
    {η : ℝ × Space3 → Space3} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) :
    Integrable (heatIntegrand G z η) (stripMeasure σ S) :=
  (hz.integrable_inner (continuous_heatAdj hη) (hasCompactSupport_heatAdj hη hs)).neg.sub (integrable_flux hG hη hs)

lemma integrable_inner_test {w : Space3 → Space3}
    (hw : ∀ R : ℝ, 0 < R → MemLp w 2 (volume.restrict (Metric.ball (0 : Space3) R))) {ψ : Space3 → Space3}
    (hψ : Continuous ψ) (hs : HasCompactSupport ψ) : Integrable fun y => inner ℝ (w y) (ψ y) := by
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ tsupport ψ ⊆ Metric.ball (0 : Space3) R := by
    obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_ball (0 : Space3)
    exact ⟨max R 1, by positivity, hR.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  have hint := integrable_inner_memLp (hw R hR0) (hψ.memLp_of_hasCompactSupport hs)
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 hint
  intro y hy
  refine hR (subset_tsupport ψ fun h0 => hy ?_)
  simp [h0]

/-- The difference of two solutions. -/
lemma _root_.NavierStokesPrevalence.SatisfiesForcedHeatEq.subJoint {σ S : ℝ} {G₁ G₂ : ℝ → Space3 → Fin 3 → Fin 3 → ℝ} {z₁ z₂ : ℝ → Space3 → Space3}
    (h₁ : SatisfiesForcedHeatEq σ S G₁ z₁) (h₂ : SatisfiesForcedHeatEq σ S G₂ z₂)
    (hG₁ : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => G₁ tx.1 tx.2 i k) 2 (stripMeasure σ S))
    (hG₂ : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => G₂ tx.1 tx.2 i k) 2 (stripMeasure σ S))
    (hz₁ : LocStrip σ S z₁) (hz₂ : LocStrip σ S z₂) :
    SatisfiesForcedHeatEq σ S (fun s y i k => G₁ s y i k - G₂ s y i k) (fun s y => z₁ s y - z₂ s y) := by
  refine .ofWeakJoint (fun s hs R hR => (h₁.1 s hs R hR).sub (h₂.1 s hs R hR)) ?_ ?_
  · intro s hs φ hφ
    have hc := continuous_gradScalar_of_smooth hφ.1
    have hcs := hasCompactSupport_gradScalar hφ
    simp_rw [inner_sub_left]
    rw [integral_sub (integrable_inner_test (h₁.1 s hs) hc hcs) (integrable_inner_test (h₂.1 s hs) hc hcs),
      h₁.2.1 s hs φ hφ, h₂.2.1 s hs φ hφ, sub_zero]
  · intro η hη hs hsub hdiv
    have hF : ∀ s : ℝ, ∀ y : Space3,
        heatIntegrand (fun s y i k => G₁ s y i k - G₂ s y i k) (fun s y => z₁ s y - z₂ s y) η (s, y) =
          heatIntegrand G₁ z₁ η (s, y) - heatIntegrand G₂ z₂ η (s, y) := by
      intro s y
      simp only [heatIntegrand, inner_sub_left, sub_mul, Finset.sum_sub_distrib]
      ring
    simp_rw [hF]
    rw [integral_integral_sub (integrable_heatIntegrand hG₁ hz₁ hη hs) (integrable_heatIntegrand hG₂ hz₂ hη hs),
      h₁.weakJoint hη hs hsub hdiv, h₂.weakJoint hη hs hsub hdiv, sub_zero]

end NavierStokesPrevalence.Recovery
