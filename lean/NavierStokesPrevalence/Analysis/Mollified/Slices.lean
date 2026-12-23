-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Mollified.Kernel
public import NavierStokesPrevalence.Analysis.Mollified.JointRep
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.Mollified

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Functions whose time slices come from a jointly measurable function -/

/-- Lebesgue measure on `(a, b) × ℝ³`. -/
noncomputable abbrev stm (a b : ℝ) : Measure (ℝ × Space3) :=
  (volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)

/-- Almost every time slice of `f` agrees almost everywhere with a function in `L^p((a, b) × ℝ³)`. -/
def JM (a b : ℝ) (p : ℝ≥0∞) (f : ℝ → Space3 → ℝ) : Prop :=
  ∃ F : ℝ × Space3 → ℝ, MemLp F p (stm a b) ∧
    ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), f t =ᵐ[volume] fun x => F (t, x)

/-- The iterated integral over `(a, b) × ℝ³`. -/
noncomputable abbrev iter (a b : ℝ) (f : ℝ → Space3 → ℝ) : ℝ := ∫ t in Set.Ioo a b, ∫ x : Space3, f t x

variable {a b : ℝ} {p q r : ℝ≥0∞} {f g : ℝ → Space3 → ℝ}

lemma JM.of_memLp (h : MemLp (fun tx : ℝ × Space3 => f tx.1 tx.2) p (stm a b)) : JM a b p f :=
  ⟨_, h, Eventually.of_forall fun _ => ae_eq_rfl⟩

lemma JM.congr (h : JM a b p f) (hfg : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), g t =ᵐ[volume] f t) : JM a b p g := by
  obtain ⟨F, hF, hfF⟩ := h
  refine ⟨F, hF, ?_⟩
  filter_upwards [hfF, hfg] with t h1 h2 using h2.trans h1

lemma JM.add (hf : JM a b p f) (hg : JM a b p g) : JM a b p (fun t x => f t x + g t x) := by
  obtain ⟨F, hF, hfF⟩ := hf
  obtain ⟨G, hG, hgG⟩ := hg
  refine ⟨_, hF.add hG, ?_⟩
  filter_upwards [hfF, hgG] with t h1 h2
  filter_upwards [h1, h2] with x h3 h4
  simp [h3, h4]

lemma JM.neg (hf : JM a b p f) : JM a b p (fun t x => -f t x) := by
  obtain ⟨F, hF, hfF⟩ := hf
  refine ⟨_, hF.neg, ?_⟩
  filter_upwards [hfF] with t h1
  filter_upwards [h1] with x h3
  simp [h3]

lemma JM.sub (hf : JM a b p f) (hg : JM a b p g) : JM a b p (fun t x => f t x - g t x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma JM.zero : JM a b p (fun _ _ => 0) := ⟨0, MemLp.zero, Eventually.of_forall fun _ => ae_eq_rfl⟩

lemma JM.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → Space3 → ℝ} (hf : ∀ i ∈ s, JM a b p (f i)) :
    JM a b p (fun t x => ∑ i ∈ s, f i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using JM.zero
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma JM.mul (hf : JM a b p f) (hg : JM a b q g) [hpqr : ENNReal.HolderTriple p q r] :
    JM a b r (fun t x => f t x * g t x) := by
  obtain ⟨F, hF, hfF⟩ := hf
  obtain ⟨G, hG, hgG⟩ := hg
  refine ⟨fun tx => F tx * G tx, MemLp.fun_mul (p := p) (q := q) hF hG, ?_⟩
  filter_upwards [hfF, hgG] with t h1 h2
  filter_upwards [h1, h2] with x h3 h4
  simp [h3, h4]

lemma JM.const_mul (c : ℝ) (hf : JM a b p f) : JM a b p (fun t x => c * f t x) := by
  obtain ⟨F, hF, hfF⟩ := hf
  refine ⟨_, hF.const_mul c, ?_⟩
  filter_upwards [hfF] with t h1
  filter_upwards [h1] with x h3
  simp [h3]

lemma JM.sq (hf : JM a b 2 f) : JM a b 1 (fun t x => f t x ^ 2) := by
  simpa [_root_.sq] using JM.mul (r := 1) hf hf

lemma JM.abs (hf : JM a b p f) : JM a b p (fun t x => |f t x|) := by
  obtain ⟨F, hF, hfF⟩ := hf
  refine ⟨_, hF.norm, ?_⟩
  filter_upwards [hfF] with t h1
  filter_upwards [h1] with x h3
  simp [h3]

/-- Functions of time only. -/
lemma JM.time_mul {c : ℝ → ℝ} (hc : ContinuousOn c (Set.Icc a b)) (hf : JM a b p f) :
    JM a b p (fun t x => c t * f t x) := by
  obtain ⟨F, hF, hfF⟩ := hf
  have hcm : AEStronglyMeasurable (fun tx : ℝ × Space3 => c tx.1) (stm a b) :=
    ((hc.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).comp_fst
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hbd : ∀ᵐ tx ∂(stm a b), ‖c tx.1‖ ≤ M := by
    have h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ‖c t‖ ≤ M := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hM t (Set.Ioo_subset_Icc_self ht)
    exact Measure.quasiMeasurePreserving_fst.ae h1
  refine ⟨fun tx => c tx.1 * F tx, MemLp.fun_mul (p := ∞) (q := p) (memLp_top_of_bound hcm M hbd) hF, ?_⟩
  filter_upwards [hfF] with t h1
  filter_upwards [h1] with x h3
  simp [h3]

lemma stm_mono {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) : stm a' b' ≤ stm a b :=
  Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo ha hb) le_rfl) le_rfl

lemma JM.mono {a' b' : ℝ} (hf : JM a b p f) (ha : a ≤ a') (hb : b' ≤ b) : JM a' b' p f := by
  obtain ⟨F, hF, hfF⟩ := hf
  exact ⟨F, hF.mono_measure (stm_mono ha hb), ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo ha hb) hfF⟩

/-- Bounded jointly measurable functions. -/
lemma JM.of_bdd {C : ℝ} (hm : AEStronglyMeasurable (fun tx : ℝ × Space3 => f tx.1 tx.2) (stm a b))
    (hC : ∀ t ∈ Set.Ioo a b, ∀ x, |f t x| ≤ C) : JM a b ∞ f := by
  refine JM.of_memLp (memLp_top_of_bound hm C ?_)
  have h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ x, |f t x| ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hC t ht
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1] with tx htx using htx tx.2

lemma JM.of_continuous (hc : Continuous fun tx : ℝ × Space3 => f tx.1 tx.2)
    (hs : HasCompactSupport fun tx : ℝ × Space3 => f tx.1 tx.2) : JM a b p f := by
  have h2 : MemLp (fun tx : ℝ × Space3 => f tx.1 tx.2) p (volume.prod volume) :=
    hc.memLp_of_hasCompactSupport hs
  exact JM.of_memLp (h2.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))

/-! ## Iterated integrals -/

lemma JM.ae_integrable (hf : JM a b 1 f) : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), Integrable (f t) := by
  obtain ⟨F, hF, hfF⟩ := hf
  filter_upwards [hfF, (memLp_one_iff_integrable.1 hF).prod_right_ae] with t h1 h2 using h2.congr h1.symm

lemma JM.ae_integral_eq {F : ℝ × Space3 → ℝ}
    (hfF : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), f t =ᵐ[volume] fun x => F (t, x)) :
    (fun t => ∫ x, f t x) =ᵐ[volume.restrict (Set.Ioo a b)] fun t => ∫ x, F (t, x) := by
  filter_upwards [hfF] with t h1 using integral_congr_ae h1

lemma JM.integrableOn (hf : JM a b 1 f) : IntegrableOn (fun t => ∫ x, f t x) (Set.Ioo a b) := by
  obtain ⟨F, hF, hfF⟩ := hf
  exact (memLp_one_iff_integrable.1 hF).integral_prod_left.congr (JM.ae_integral_eq hfF).symm

lemma iter_eq {F : ℝ × Space3 → ℝ} (hF : MemLp F 1 (stm a b))
    (hfF : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), f t =ᵐ[volume] fun x => F (t, x)) :
    iter a b f = ∫ tx, F tx ∂(stm a b) := by
  rw [integral_prod _ (memLp_one_iff_integrable.1 hF)]
  exact integral_congr_ae (JM.ae_integral_eq hfF)

lemma iter_congr (h : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), f t =ᵐ[volume] g t) : iter a b f = iter a b g := by
  refine integral_congr_ae ?_
  filter_upwards [h] with t ht using integral_congr_ae ht

lemma iter_add (hf : JM a b 1 f) (hg : JM a b 1 g) : iter a b (fun t x => f t x + g t x) = iter a b f + iter a b g := by
  rw [iter, iter, iter, ← integral_add hf.integrableOn hg.integrableOn]
  refine integral_congr_ae ?_
  filter_upwards [hf.ae_integrable, hg.ae_integrable] with t h1 h2 using integral_add h1 h2

lemma iter_neg : iter a b (fun t x => -f t x) = -iter a b f := by
  simp [iter, integral_neg]

lemma iter_sub (hf : JM a b 1 f) (hg : JM a b 1 g) : iter a b (fun t x => f t x - g t x) = iter a b f - iter a b g := by
  simpa [sub_eq_add_neg, iter_neg] using iter_add hf hg.neg

lemma iter_const_mul (c : ℝ) : iter a b (fun t x => c * f t x) = c * iter a b f := by
  simp [iter, integral_const_mul]

lemma iter_mono (hf : JM a b 1 f) (hg : JM a b 1 g)
    (h : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ᵐ x : Space3, f t x ≤ g t x) : iter a b f ≤ iter a b g := by
  refine integral_mono_ae hf.integrableOn hg.integrableOn ?_
  filter_upwards [h, hf.ae_integrable, hg.ae_integrable] with t h1 h2 h3 using integral_mono_ae h2 h3 h1

lemma iter_nonneg (h : ∀ t x, 0 ≤ f t x) : 0 ≤ iter a b f :=
  integral_nonneg fun t => integral_nonneg fun x => h t x

/-- Multiplication with bounded functions that converge pointwise. -/
lemma tendsto_iter_mul (hf : JM a b 1 f) {ψ : ℕ → ℝ → Space3 → ℝ} {φ : ℝ → Space3 → ℝ} {C : ℝ}
    (hc : ∀ n, Continuous fun tx : ℝ × Space3 => ψ n tx.1 tx.2) (hC : ∀ n t x, |ψ n t x| ≤ C)
    (hlim : ∀ t ∈ Set.Ioo a b, ∀ x, Tendsto (fun n => ψ n t x) atTop (𝓝 (φ t x))) :
    Tendsto (fun n => iter a b fun t x => f t x * ψ n t x) atTop (𝓝 (iter a b fun t x => f t x * φ t x)) := by
  obtain ⟨F, hF, hfF⟩ := hf
  have hFi := memLp_one_iff_integrable.1 hF
  have hlim' : ∀ᵐ tx ∂(stm a b), Tendsto (fun n => ψ n tx.1 tx.2) atTop (𝓝 (φ tx.1 tx.2)) := by
    have h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ x, Tendsto (fun n => ψ n t x) atTop (𝓝 (φ t x)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hlim t ht
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1] with tx htx using htx tx.2
  have hφm : AEStronglyMeasurable (fun tx : ℝ × Space3 => φ tx.1 tx.2) (stm a b) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hc n).aestronglyMeasurable) hlim'
  have hφC : ∀ᵐ tx ∂(stm a b), ‖φ tx.1 tx.2‖ ≤ C := by
    filter_upwards [hlim'] with tx htx
    exact le_of_tendsto htx.norm (Eventually.of_forall fun n => hC n _ _)
  have hφi : Integrable (fun tx : ℝ × Space3 => F tx * φ tx.1 tx.2) (stm a b) := hFi.mul_bdd hφm hφC
  have hψi : ∀ n, Integrable (fun tx : ℝ × Space3 => F tx * ψ n tx.1 tx.2) (stm a b) := fun n =>
    hFi.mul_bdd (hc n).aestronglyMeasurable (Eventually.of_forall fun tx => hC n _ _)
  have h1 : ∀ n, iter a b (fun t x => f t x * ψ n t x) = ∫ tx, F tx * ψ n tx.1 tx.2 ∂(stm a b) := fun n => by
    refine iter_eq (F := fun tx => F tx * ψ n tx.1 tx.2) (memLp_one_iff_integrable.2 (hψi n)) ?_
    filter_upwards [hfF] with t ht
    filter_upwards [ht] with x hx
    rw [hx]
  have h2 : iter a b (fun t x => f t x * φ t x) = ∫ tx, F tx * φ tx.1 tx.2 ∂(stm a b) := by
    refine iter_eq (F := fun tx => F tx * φ tx.1 tx.2) (memLp_one_iff_integrable.2 hφi) ?_
    filter_upwards [hfF] with t ht
    filter_upwards [ht] with x hx
    rw [hx]
  simp_rw [h1, h2]
  refine tendsto_integral_of_dominated_convergence (fun tx => ‖F tx‖ * C) (fun n => (hψi n).aestronglyMeasurable)
    (hFi.norm.mul_const C) (fun n => Eventually.of_forall fun tx => ?_) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC n _ _) (norm_nonneg _)
  · filter_upwards [hlim'] with tx htx using htx.const_mul _

/-! ## Curves in the energy space -/

lemma JM.coord {v : ℝ → Space3 → Space3} (hv : MemLp (fun tx : ℝ × Space3 => v tx.1 tx.2) p (stm a b)) (i : Fin 3) :
    JM a b p (fun t x => v t x i) :=
  JM.of_memLp ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hv)

/-- The components of a continuous curve in the energy space. -/
lemma JM.curve (hab : a < b) {w : ℝ → EnergySpace} (hw : ContinuousOn w (Set.Icc a b)) (i : Fin 3) :
    JM a b 2 (fun t x => (w t).1 x i) := by
  obtain ⟨u, hu, hue⟩ := exists_joint_measurable_rep_of_continuousOn hab (u := fun t => (w t).1)
    (continuous_subtype_val.comp_continuousOn hw)
  refine (JM.coord hu i).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  filter_upwards [hue t (Set.Ioo_subset_Icc_self ht)] with x hx
  rw [hx]

/-- The components of the mollified curve. -/
lemma JM.mollify (ker : MollifierKernel) {h : ℝ} (hh : 0 < h) {w : ℝ → EnergySpace}
    (hw : ContinuousOn w (Set.Icc a b)) (i : Fin 3) :
    JM a b ∞ (fun t x => NavierStokesPrevalence.mollify ker h (w t).1 x i) := by
  obtain ⟨C, hC, hbd⟩ := norm_mollify_le_const_mul_norm ker hh
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  refine JM.of_bdd (C := C * M) ?_ fun t ht x => ?_
  · have h1 : AEStronglyMeasurable (fun tx : ℝ × Space3 => NavierStokesPrevalence.mollify ker h (w tx.1).1 tx.2)
        (stm a b) := by
      have h2 : (stm a b) = (volume.prod volume).restrict (Set.Ioo a b ×ˢ (Set.univ : Set Space3)) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [h2]
      exact ((continuousOn_mollify ker hh hw).mono (Set.prod_mono Set.Ioo_subset_Icc_self le_rfl)).aestronglyMeasurable
        (measurableSet_Ioo.prod MeasurableSet.univ)
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable h1
  · calc |NavierStokesPrevalence.mollify ker h (w t).1 x i| ≤ ‖NavierStokesPrevalence.mollify ker h (w t).1 x‖ := by
          rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ i
      _ ≤ C * ‖(w t).1‖ := hbd _ _
      _ ≤ C * M := mul_le_mul_of_nonneg_left (hM t (Set.Ioo_subset_Icc_self ht)) hC.le

end NavierStokesPrevalence.Mollified
