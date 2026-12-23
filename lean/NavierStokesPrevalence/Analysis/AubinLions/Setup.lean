-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.AubinLions.SpaceTime
public import NavierStokesPrevalence.Analysis.AubinLions.Tests
public import NavierStokesPrevalence.Analysis.AubinLions.WeakCompact
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.AubinLions

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Weighted curves and weak extraction -/

/-- Projection of a time to an interval. -/
noncomputable def prj (σ S s : ℝ) : ℝ := max σ (min S s)

theorem prj_mem {σ S : ℝ} (h : σ ≤ S) (s : ℝ) : prj σ S s ∈ Set.Icc σ S :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem prj_of_mem {σ S s : ℝ} (h : s ∈ Set.Icc σ S) : prj σ S s = s := by
  rw [prj, min_eq_right h.2, max_eq_right h.1]

theorem abs_prj_sub_le (σ S s t : ℝ) : |prj σ S s - prj σ S t| ≤ |s - t| := by
  unfold prj
  rw [max_comm σ, max_comm σ, min_comm S, min_comm S]
  exact (abs_max_sub_max_le_abs _ _ _).trans (by simpa using abs_min_sub_min_le_max s S t S)

/-- The hypotheses of the compactness theorem, with the weight. -/
structure Hyp (a M σs Ss : ℕ → ℝ) (σ S : ℝ) (z : ℕ → ℝ → Space3 → Space3)
    (g : ℕ → ℝ → Space3 → Fin 3 → Space3) : Prop where
  ha : ∀ n, 0 < a n
  haM : ∀ n, a n ^ 2 * M n ≤ (1 / 2 : ℝ) ^ n
  hI : ∀ j, 0 ≤ σs j ∧ σs j ≤ Ss j ∧ Ss j ≤ 1
  hσ : Tendsto σs atTop (𝓝 σ)
  hS : Tendsto Ss atTop (𝓝 S)
  hz : ∀ (j n : ℕ), AEStronglyMeasurable (fun q : ℝ × Space3 => z j q.1 q.2)
    ((volume.restrict (Set.Ioo (σs j) (Ss j))).prod (volume.restrict (Metric.ball (0 : Space3) ((n : ℝ) + 1))))
  hg : ∀ (j n : ℕ) (i : Fin 3), MemLp (fun q : ℝ × Space3 => g j q.1 q.2 i) 2
    ((volume.restrict (Set.Ioo (σs j) (Ss j))).prod (volume.restrict (Metric.ball (0 : Space3) ((n : ℝ) + 1))))
  hw : ∀ j, ∀ᵐ s ∂(volume.restrict (Set.Ioo (σs j) (Ss j))), WeakGrad (z j s) (g j s)
  hb : ∀ (j : ℕ), ∀ s ∈ Set.Icc (σs j) (Ss j), ∀ n : ℕ,
    MemLp (z j s) 2 (volume.restrict (Metric.ball (0 : Space3) ((n : ℝ) + 1))) ∧
      ∫ y in Metric.ball (0 : Space3) ((n : ℝ) + 1), ‖z j s y‖ ^ 2 ≤ M n
  hgb : ∀ (j n : ℕ), ∫ s in Set.Ioo (σs j) (Ss j), ∫ y in Metric.ball (0 : Space3) ((n : ℝ) + 1),
    gradNormSq (g j) s y ≤ M n
  heq : ∀ η : Space3 → Space3, IsSmoothCompactVec η → ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ j,
    ∀ s ∈ Set.Icc (σs j) (Ss j), ∀ t ∈ Set.Icc (σs j) (Ss j), |s - t| < ρ →
      |(∫ y : Space3, inner ℝ (z j s y) (η y)) - (∫ y : Space3, inner ℝ (z j t y) (η y))| < ε

namespace Hyp

variable {a M σs Ss : ℕ → ℝ} {σ S : ℝ} {z : ℕ → ℝ → Space3 → Space3} {g : ℕ → ℝ → Space3 → Fin 3 → Space3}

theorem comp (H : Hyp a M σs Ss σ S z g) {sub : ℕ → ℕ} (hsub : StrictMono sub) :
    Hyp a M (fun j => σs (sub j)) (fun j => Ss (sub j)) σ S (fun j => z (sub j)) (fun j => g (sub j)) where
  ha := H.ha
  haM := H.haM
  hI := fun j => H.hI _
  hσ := H.hσ.comp hsub.tendsto_atTop
  hS := H.hS.comp hsub.tendsto_atTop
  hz := fun j => H.hz _
  hg := fun j => H.hg _
  hw := fun j => H.hw _
  hb := fun j => H.hb _
  hgb := fun j => H.hgb _
  heq := fun η hη ε hε => by
    obtain ⟨ρ, hρ, h⟩ := H.heq η hη ε hε
    exact ⟨ρ, hρ, fun j => h _⟩

variable (H : Hyp a M σs Ss σ S z g)
include H

theorem M_nonneg (n : ℕ) : 0 ≤ M n :=
  (integral_nonneg fun _ => sq_nonneg _).trans (H.hb 0 (σs 0) ⟨le_rfl, (H.hI 0).2.1⟩ n).2

theorem slice (j : ℕ) (s : ℝ) :
    MemLp (fun x => wt a ‖x‖ • z j (prj (σs j) (Ss j) s) x) 2 (volume : Measure Space3) ∧
      ∫⁻ x, ‖wt a ‖x‖ • z j (prj (σs j) (Ss j) s) x‖ₑ ^ 2 ≤ 2 :=
  slice_wt H.ha H.haM (H.hb j _ (prj_mem (H.hI j).2.1 s))

/-- The weighted curve, constant outside its interval. -/
noncomputable def P (j : ℕ) (s : ℝ) : L2Field := (H.slice j s).1.toLp _

theorem norm_P (j : ℕ) (s : ℝ) : ‖H.P j s‖ ≤ 2 := norm_toLp_le_two _ (H.slice j s).2

theorem inner_P (j : ℕ) (s : ℝ) {η : Space3 → Space3} (hη : IsSmoothCompactVec η) :
    (inner ℝ (H.P j s) (twLp H.ha hη) : ℝ) = ∫ y, (inner ℝ (z j (prj (σs j) (Ss j) s) y) (η y) : ℝ) := by
  rw [P, twLp, inner_toLp]
  exact integral_congr_ae (Eventually.of_forall fun x => inner_wt_tw H.ha _ _ _)

/-- On its interval the field is the weighted curve divided by the weight. -/
theorem z_ae (j : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (σs j) (Ss j)) :
    z j s =ᵐ[volume] fun x => (wt a ‖x‖)⁻¹ • H.P j s x := by
  filter_upwards [(H.slice j s).1.coeFn_toLp] with x hx
  rw [P, hx, prj_of_mem hs, smul_smul, inv_mul_cancel₀ (wt_pos H.ha _).ne', one_smul]

theorem P_equi {η : Space3 → Space3} (hη : IsSmoothCompactVec η) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ j s t, |s - t| < ρ →
      |(inner ℝ (H.P j s) (twLp H.ha hη) : ℝ) - inner ℝ (H.P j t) (twLp H.ha hη)| < ε := by
  obtain ⟨ρ, hρ, h⟩ := H.heq η hη ε hε
  refine ⟨ρ, hρ, fun j s t hst => ?_⟩
  rw [H.inner_P, H.inner_P]
  exact h j _ (prj_mem (H.hI j).2.1 s) _ (prj_mem (H.hI j).2.1 t) ((abs_prj_sub_le _ _ _ _).trans_lt hst)

theorem z_memLp (j n : ℕ) : MemLp (fun q : ℝ × Space3 => z j q.1 q.2) 2
    ((volume.restrict (Set.Ioo (σs j) (Ss j))).prod (volume.restrict (Metric.ball (0 : Space3) ((n : ℝ) + 1)))) := by
  have hm := H.hz j n
  have hm2 : AEStronglyMeasurable (fun q : ℝ × Space3 => ‖z j q.1 q.2‖ ^ 2)
      ((volume.restrict (Set.Ioo (σs j) (Ss j))).prod (volume.restrict (Metric.ball (0 : Space3) ((n : ℝ) + 1)))) :=
    hm.norm.pow 2
  rw [memLp_two_iff_integrable_sq_norm hm, integrable_prod_iff hm2]
  have hin : ∀ᵐ s ∂(volume.restrict (Set.Ioo (σs j) (Ss j))), s ∈ Set.Icc (σs j) (Ss j) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s hs => Set.Ioo_subset_Icc_self hs
  constructor
  · filter_upwards [hin] with s hs
    exact (H.hb j s hs n).1.norm.integrable_sq
  · refine Integrable.of_bound hm2.norm.integral_prod_right' (M n) ?_
    filter_upwards [hin] with s hs
    simp only [Real.norm_eq_abs, abs_pow, abs_norm]
    rw [abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
    exact (H.hb j s hs n).2

theorem z_int_le (j n : ℕ) : ∫ s in Set.Ioo (σs j) (Ss j), ∫ y in Metric.ball (0 : Space3) ((n : ℝ) + 1),
    ‖z j s y‖ ^ 2 ≤ M n := by
  have h1 : ∫ s in Set.Ioo (σs j) (Ss j), ∫ y in Metric.ball (0 : Space3) ((n : ℝ) + 1), ‖z j s y‖ ^ 2 ≤
      ∫ _ in Set.Ioo (σs j) (Ss j), M n := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun s => integral_nonneg fun x => sq_nonneg _)
      (integrableOn_const (by simp)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (H.hb j s (Set.Ioo_subset_Icc_self hs) n).2
  refine h1.trans ?_
  have h2 := H.hI j
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le h2.2.1]
  have := H.M_nonneg n
  nlinarith [h2.1, h2.2.2]

theorem g_int_le (j n : ℕ) (i : Fin 3) : ∫ s in Set.Ioo (σs j) (Ss j),
    ∫ y in Metric.ball (0 : Space3) ((n : ℝ) + 1), ‖g j s y i‖ ^ 2 ≤ M n := by
  refine le_trans ?_ (H.hgb j n)
  have hi : ∀ i, Integrable (fun q : ℝ × Space3 => ‖g j q.1 q.2 i‖ ^ 2)
      ((volume.restrict (Set.Ioo (σs j) (Ss j))).prod
        (volume.restrict (Metric.ball (0 : Space3) ((n : ℝ) + 1)))) := fun i => (H.hg j n i).norm.integrable_sq
  have hs : Integrable (fun q : ℝ × Space3 => gradNormSq (g j) q.1 q.2)
      ((volume.restrict (Set.Ioo (σs j) (Ss j))).prod
        (volume.restrict (Metric.ball (0 : Space3) ((n : ℝ) + 1)))) := integrable_finsetSum _ fun i _ => hi i
  rw [← integral_prod _ (hi i), ← integral_prod _ hs]
  refine integral_mono (hi i) hs fun q => ?_
  exact Finset.single_le_sum (f := fun i => ‖g j q.1 q.2 i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem U_mem (j : ℕ) : MemLp (stf a (σs j) (Ss j) (z j)) 2 stm ∧
    ∫⁻ p, ‖stf a (σs j) (Ss j) (z j) p‖ₑ ^ 2 ∂stm ≤ 2 :=
  memLp_stf H.ha H.haM (H.hI j).1 (H.hI j).2.2 (H.z_memLp j) (H.z_int_le j)

theorem V_mem (j : ℕ) (i : Fin 3) : MemLp (stf a (σs j) (Ss j) fun s x => g j s x i) 2 stm ∧
    ∫⁻ p, ‖stf a (σs j) (Ss j) (fun s x => g j s x i) p‖ₑ ^ 2 ∂stm ≤ 2 :=
  memLp_stf H.ha H.haM (H.hI j).1 (H.hI j).2.2 (fun n => H.hg j n i) (fun n => H.g_int_le j n i)

/-- The weighted field on space-time. -/
noncomputable def U (j : ℕ) : L2ST := (H.U_mem j).1.toLp _

/-- The weighted derivatives on space-time. -/
noncomputable def V (j : ℕ) (i : Fin 3) : L2ST := (H.V_mem j i).1.toLp _

theorem norm_U (j : ℕ) : ‖H.U j‖ ≤ 2 := norm_toLp_le_two _ (H.U_mem j).2

theorem norm_V (j : ℕ) (i : Fin 3) : ‖H.V j i‖ ≤ 2 := norm_toLp_le_two _ (H.V_mem j i).2

theorem U_ae (j : ℕ) : ∀ᵐ s ∂tm, ∀ᵐ x : Space3, H.U j (s, x) = stf a (σs j) (Ss j) (z j) (s, x) :=
  Measure.ae_ae_of_ae_prod (H.U_mem j).1.coeFn_toLp

theorem V_ae (j : ℕ) (i : Fin 3) :
    ∀ᵐ s ∂tm, ∀ᵐ x : Space3, H.V j i (s, x) = stf a (σs j) (Ss j) (fun s x => g j s x i) (s, x) :=
  Measure.ae_ae_of_ae_prod (H.V_mem j i).1.coeFn_toLp

theorem slice_U (j : ℕ) {η : Space3 → Space3} (hη : IsSmoothCompactVec η) :
    ∀ᵐ s ∂tm, ∫ x, (inner ℝ (H.U j (s, x)) (tw a η x) : ℝ) =
      (Set.Ioo (σs j) (Ss j)).indicator (fun s => (inner ℝ (H.P j s) (twLp H.ha hη) : ℝ)) s := by
  filter_upwards [H.U_ae j] with s hs
  by_cases hmem : s ∈ Set.Ioo (σs j) (Ss j)
  · rw [Set.indicator_of_mem hmem, H.inner_P, prj_of_mem (Set.Ioo_subset_Icc_self hmem)]
    refine integral_congr_ae ?_
    filter_upwards [hs] with x hx
    rw [hx, stf_of_mem _ hmem, inner_wt_tw H.ha]
  · rw [Set.indicator_of_notMem hmem]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hs] with x hx
    rw [hx, stf_of_notMem _ hmem, inner_zero_left]
    rfl

theorem weakGrad_ae (j : ℕ) : ∀ᵐ s ∂tm, s ∈ Set.Ioo (σs j) (Ss j) → WeakGrad (z j s) (g j s) :=
  ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).1 (H.hw j))

/-- The weak gradient relation in weighted form, for all tests at once. -/
theorem slice_V (j : ℕ) : ∀ᵐ s ∂tm, ∀ (i : Fin 3) (η : Space3 → Space3) (hη : IsSmoothCompactVec η),
    ∫ x, (inner ℝ (H.V j i (s, x)) (tw a η x) : ℝ) =
      (Set.Ioo (σs j) (Ss j)).indicator
        (fun s => -(inner ℝ (H.P j s) (twLp H.ha (isSmoothCompactVec_partialDerivVec hη i)) : ℝ)) s := by
  filter_upwards [ae_all_iff.2 (H.V_ae j), H.weakGrad_ae j] with s hs hw i η hη
  by_cases hmem : s ∈ Set.Ioo (σs j) (Ss j)
  · rw [Set.indicator_of_mem hmem, H.inner_P, prj_of_mem (Set.Ioo_subset_Icc_self hmem), ← hw hmem i η hη]
    refine integral_congr_ae ?_
    filter_upwards [hs i] with x hx
    rw [hx, stf_of_mem _ hmem, inner_wt_tw H.ha]
  · rw [Set.indicator_of_notMem hmem]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hs i] with x hx
    rw [hx, stf_of_notMem _ hmem, inner_zero_left]
    rfl

end Hyp

/-- Weak limits of the weighted curves, fields and derivatives. -/
structure Lim {a M σs Ss : ℕ → ℝ} {σ S : ℝ} {z : ℕ → ℝ → Space3 → Space3} {g : ℕ → ℝ → Space3 → Fin 3 → Space3}
    (H : Hyp a M σs Ss σ S z g) (P0 : ℝ → L2Field) (Z : L2ST) (G : Fin 3 → L2ST) : Prop where
  nP : ∀ s, ‖P0 s‖ ≤ 2
  nG : ∀ i, ‖G i‖ ≤ 2
  hP : ∀ s e, Tendsto (fun j => (inner ℝ (H.P j s) e : ℝ)) atTop (𝓝 (inner ℝ (P0 s) e))
  hZ : ∀ e, Tendsto (fun j => (inner ℝ (H.U j) e : ℝ)) atTop (𝓝 (inner ℝ Z e))
  hG : ∀ i e, Tendsto (fun j => (inner ℝ (H.V j i) e : ℝ)) atTop (𝓝 (inner ℝ (G i) e))

/-- Weak extraction. -/
theorem exists_lim {a M σs Ss : ℕ → ℝ} {σ S : ℝ} {z : ℕ → ℝ → Space3 → Space3}
    {g : ℕ → ℝ → Space3 → Fin 3 → Space3} (H : Hyp a M σs Ss σ S z g) :
    ∃ (sub : ℕ → ℕ) (hsub : StrictMono sub) (P0 : ℝ → L2Field) (Z : L2ST) (G : Fin 3 → L2ST),
      Lim (H.comp hsub) P0 Z G := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have c1 : SecondCountableTopology L2Field := inferInstance
  have c2 : SecondCountableTopology L2ST := inferInstance
  obtain ⟨s1, hs1, P0, hP0, hP⟩ := exists_subseq_weak_time H.P H.norm_P
    (T := {e | ∃ (η : Space3 → Space3) (hη : IsSmoothCompactVec η), e = twLp H.ha hη})
    (fun v hv => tw_total H.ha v fun η hη => hv _ ⟨η, hη, rfl⟩)
    (by rintro _ ⟨η, hη, rfl⟩; exact H.P_equi hη)
  obtain ⟨s2, hs2, W, hW1, hW2⟩ := exists_subseq_weak
    (fun j (i : Option (Fin 3)) => i.elim (H.U (s1 j)) (fun i => H.V (s1 j) i)) (C := 2)
    (by rintro j (_ | i); exacts [H.norm_U _, H.norm_V _ i])
  refine ⟨s1 ∘ s2, hs1.comp hs2, P0, W none, fun i => W (some i), hP0, fun i => hW1 _, ?_, ?_, ?_⟩
  · exact fun s e => (hP s e).comp hs2.tendsto_atTop
  · exact fun e => hW2 none e
  · exact fun i e => hW2 (some i) e

end NavierStokesPrevalence.AubinLions
