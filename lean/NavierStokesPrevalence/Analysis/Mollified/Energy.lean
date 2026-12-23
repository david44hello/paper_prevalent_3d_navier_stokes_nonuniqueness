-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.LocalEnergy
public import NavierStokesPrevalence.Analysis.Mollified.Slices
public import NavierStokesPrevalence.Analysis.Mollified.Cutoff
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.Mollified

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Weak solutions of the forced heat equation and their energy identity -/

lemma norm_sq_eq_sum (v : Space3) : ‖v‖ ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

lemma inner_eq_sum (v w : Space3) : inner ℝ v w = ∑ i : Fin 3, v i * w i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

/-- A square-integrable weak solution on `(a, b) × ℝ³` of `∂_t v - Δ v + div G + ∇ p = 0`, `div v = 0`. -/
structure HeatSol (a b : ℝ) (G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (v : ℝ → EnergySpace)
    (gradV : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ) : Prop where
  cont : ContinuousOn v (Set.Icc a b)
  grad_memLp : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradV tx.1 tx.2 i) 2 (stm a b)
  weak_grad : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
    ∫ x : Space3, inner ℝ (gradV t x i) (η x) = -(∫ x : Space3, inner ℝ ((v t).1 x) (partialDerivVec i η x))
  pressure : MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2 (stm a b)
  flux : ∀ i k : Fin 3, JM a b 2 (fun t x => G t x i k)
  eq : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
    tsupport η ⊆ Set.Ioo a b ×ˢ (Set.univ : Set Space3) →
    ∫ t in Set.Ioo a b, ∫ x : Space3,
      (-inner ℝ ((v t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
        - ∑ i : Fin 3, ∑ k : Fin 3, G t x i k * partialDerivScalar k (fun y => η (t, y) i) x
        - p t x * divVec (fun y => η (t, y)) x) = 0

variable {a b : ℝ} {G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ} {v : ℝ → EnergySpace}
  {gradV : ℝ → Space3 → Fin 3 → Space3} {p : ℝ → Space3 → ℝ}

lemma JM.gradComp (hg : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradV tx.1 tx.2 i) 2 (stm a b)) (k i : Fin 3) :
    JM a b 2 (fun t x => (gradV t x k) i) := JM.coord (hg k) i

lemma JM.gradNormSq (hg : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradV tx.1 tx.2 i) 2 (stm a b)) :
    JM a b 1 (fun t x => NavierStokesPrevalence.gradNormSq gradV t x) := by
  simp only [NavierStokesPrevalence.gradNormSq, norm_sq_eq_sum]
  exact JM.sum _ fun k _ => JM.sum _ fun i _ => (JM.gradComp hg k i).sq

lemma JM.curveNormSq (hab : a < b) (hv : ContinuousOn v (Set.Icc a b)) :
    JM a b 1 (fun t x => ‖(v t).1 x‖ ^ 2) := by
  simp only [norm_sq_eq_sum]
  exact JM.sum _ fun i _ => (JM.curve hab hv i).sq

lemma integrable_norm_sq (u : EnergySpace) : Integrable (fun x : Space3 => ‖u.1 x‖ ^ 2) :=
  (Lp.memLp u.1).norm.integrable_sq

/-- Convergence on one time slice. -/
lemma tendsto_slice {ψ : ℕ → Space3 → ℝ} {C : ℝ} (hc : ∀ n, Continuous (ψ n)) (hC : ∀ n x, |ψ n x| ≤ C)
    (hlim : ∀ x, Tendsto (fun n => ψ n x) atTop (𝓝 1)) (u : EnergySpace) :
    Tendsto (fun n => ∫ x : Space3, ψ n x * ‖u.1 x‖ ^ 2) atTop (𝓝 (‖u‖ ^ 2)) := by
  rw [energy_norm_sq u]
  refine tendsto_integral_of_dominated_convergence (fun x => C * ‖u.1 x‖ ^ 2) (fun n => ?_)
    ((integrable_norm_sq u).const_mul C) (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · exact (hc n).aestronglyMeasurable.mul (integrable_norm_sq u).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖u.1 x‖)]
    exact mul_le_mul_of_nonneg_right (hC n x) (sq_nonneg _)
  · simpa using (hlim x).mul_const (‖u.1 x‖ ^ 2)

/-- The energy identity of a weak solution whose flux is `v ⊗ B + F` with a bounded solenoidal drift `B`: the drift does not
contribute. -/
theorem HeatSol.energy_drift (hab : a < b) (hs : HeatSol a b G v gradV p) {B : ℝ → Space3 → Space3}
    (hBm : AEStronglyMeasurable (fun tx : ℝ × Space3 => B tx.1 tx.2) (stm a b)) {C_B : ℝ}
    (hBb : ∀ t ∈ Set.Icc a b, ∀ x : Space3, ‖B t x‖ ≤ C_B)
    (hBd : ∀ t ∈ Set.Icc a b, ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ → ∫ x : Space3, inner ℝ (B t x) (gradScalar φ x) = 0)
    {F : ℝ → Space3 → Fin 3 → Fin 3 → ℝ} (hF : ∀ i k : Fin 3, JM a b 2 (fun t x => F t x i k))
    (hG : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ᵐ x : Space3, ∀ i k : Fin 3,
      G t x i k = outerProd ((v t).1 x) (B t x) i k + F t x i k) :
    ∀ s ∈ Set.Icc a b, (1 / 2 : ℝ) * ‖v s‖ ^ 2 + iter a s (fun t x => gradNormSq gradV t x) =
      (1 / 2 : ℝ) * ‖v a‖ ^ 2 + iter a s (fun t x => ∑ i : Fin 3, ∑ k : Fin 3, F t x i k * (gradV t x k) i) := by
  intro s hsab
  choose F' hF' hFF' using hF
  have hFF : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ᵐ x : Space3, ∀ i k : Fin 3, F t x i k = F' i k (t, x) := by
    have h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ i k : Fin 3, (fun x => F t x i k) =ᵐ[volume] fun x => F' i k (t, x) :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun k => hFF' i k
    filter_upwards [h1] with t ht
    exact ae_all_iff.2 fun i => ae_all_iff.2 fun k => ht i k
  obtain ⟨φ, C, hφ, hφs, hφt, hφC, hφ1, hΔc, hΔC, hΔ0, hdc, hdC, hd0⟩ := exists_cutoffs a b hab
  have key := fun n => parabolic_local_energy_identity_proved a b v gradV B (fun t x i k => F' i k (t, x)) p hab hs.cont
    hs.grad_memLp hs.weak_grad hBm ⟨C_B, hBb⟩ hBd hF' hs.pressure (fun η h1 h2 h3 => by
      rw [← hs.eq η h1 h2 h3]
      refine integral_congr_ae ?_
      filter_upwards [hG, hFF] with t h4 h5
      refine integral_congr_ae ?_
      filter_upwards [h4, h5] with x h6 h7
      simp only [h6, h7]) (φ n) (hφ n) (hφs n) s hsab
  have hsub : Set.Ioo a s ⊆ Set.Icc a b := fun t ht => ⟨ht.1.le, ht.2.le.trans hsab.2⟩
  have hv := fun i => (JM.curve hab hs.cont i).mono le_rfl hsab.2
  have hv2 := (JM.curveNormSq hab hs.cont).mono le_rfl hsab.2
  have hg := fun k i => (JM.gradComp hs.grad_memLp k i).mono le_rfl hsab.2
  have hg2 := (JM.gradNormSq hs.grad_memLp).mono le_rfl hsab.2
  have hp := (JM.of_memLp hs.pressure).mono le_rfl hsab.2
  have hFj : ∀ i k, JM a s 2 (fun t x => F' i k (t, x)) := fun i k =>
    (JM.of_memLp (f := fun t x => F' i k (t, x)) (hF' i k)).mono le_rfl hsab.2
  have hBj : ∀ k, JM a s ∞ (fun t x => B t x k) := fun k => by
    refine (JM.of_bdd (C := C_B) ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hBm)
      fun t ht x => ?_).mono le_rfl hsab.2
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ k).trans (hBb t (Set.Ioo_subset_Icc_self ht) x)
  -- the three groups of terms
  let f0 : ℝ → Space3 → ℝ := fun t x => ∑ i : Fin 3, ∑ k : Fin 3, F' i k (t, x) * (gradV t x k) i
  let f1 : ℝ → Space3 → ℝ := fun t x => (1 / 2 : ℝ) * ‖(v t).1 x‖ ^ 2
  let f2 : Fin 3 → ℝ → Space3 → ℝ := fun k t x =>
    (1 / 2 : ℝ) * ‖(v t).1 x‖ ^ 2 * B t x k + ∑ i : Fin 3, F' i k (t, x) * (v t).1 x i + p t x * (v t).1 x k
  have hf0 : JM a s 1 f0 := JM.sum _ fun i _ => JM.sum _ fun k _ => JM.mul (r := 1) (hFj i k) (hg k i)
  have hf1 : JM a s 1 f1 := hv2.const_mul _
  have hf2 : ∀ k, JM a s 1 (f2 k) := fun k =>
    ((JM.mul (r := 1) (hv2.const_mul (1 / 2)) (hBj k)).add
      (JM.sum _ fun i _ => JM.mul (r := 1) (hFj i k) (hv i))).add (JM.mul (r := 1) hp (hv k))
  have hφj : ∀ n, JM a s ∞ (fun t x => φ n (t, x)) := fun n => JM.of_continuous (hφ n).continuous (hφs n)
  have hΔj : ∀ n, JM a s ∞ (fun t x => laplacianScalar (fun y => φ n (t, y)) x) := fun n =>
    JM.of_bdd (hΔc n).aestronglyMeasurable fun t _ x => hΔC n t x
  have hdj : ∀ n k, JM a s ∞ (fun t x => partialDerivScalar k (fun y => φ n (t, y)) x) := fun n k =>
    JM.of_bdd (hdc n k).aestronglyMeasurable fun t _ x => hdC n k t x
  have hrhs : ∀ n, (∫ t in Set.Ioo a s, ∫ x : Space3, ((1 / 2 : ℝ) * ‖(v t).1 x‖ ^ 2 *
        (timeDerivScalar (φ n) t x + laplacianScalar (fun y => φ n (t, y)) x + inner ℝ (B t x) (gradScalar (fun y => φ n (t, y)) x))
      + ∑ i : Fin 3, ∑ k : Fin 3, F' i k (t, x) * (φ n (t, x) * (gradV t x k) i + ((v t).1 x i) * partialDerivScalar k (fun y => φ n (t, y)) x)
      + p t x * inner ℝ ((v t).1 x) (gradScalar (fun y => φ n (t, y)) x))) =
      iter a s (fun t x => f0 t x * φ n (t, x)) + iter a s (fun t x => f1 t x * laplacianScalar (fun y => φ n (t, y)) x) +
        ∑ k, iter a s (fun t x => f2 k t x * partialDerivScalar k (fun y => φ n (t, y)) x) := by
    intro n
    have h1 := JM.mul (r := 1) hf0 (hφj n)
    have h2 := JM.mul (r := 1) hf1 (hΔj n)
    have h3 := fun k => JM.mul (r := 1) (hf2 k) (hdj n k)
    rw [← iter_add h1 h2, Fin.sum_univ_three, ← iter_add (h3 0) (h3 1), ← iter_add ((h3 0).add (h3 1)) (h3 2),
      ← iter_add (h1.add h2) (((h3 0).add (h3 1)).add (h3 2))]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hgs : ∀ k, gradScalar (fun y => φ n (t, y)) x k = partialDerivScalar k (fun y => φ n (t, y)) x := fun k => rfl
    simp only [f0, f1, f2, hφt n t (hsub ht) x, inner_eq_sum, hgs, Fin.sum_univ_three]
    ring
  simp only [hrhs] at key
  have hlhs : ∀ n, (∫ t in Set.Ioo a s, ∫ x : Space3, φ n (t, x) * gradNormSq gradV t x) =
      iter a s (fun t x => gradNormSq gradV t x * φ n (t, x)) := fun n => by simp only [iter, mul_comm]
  simp only [hlhs] at key
  -- pass to the limit
  have hsl : ∀ t ∈ Set.Icc a b, Tendsto (fun n => (1 / 2 : ℝ) * ∫ x : Space3, φ n (t, x) * ‖(v t).1 x‖ ^ 2) atTop
      (𝓝 ((1 / 2 : ℝ) * ‖v t‖ ^ 2)) := fun t ht =>
    (tendsto_slice (fun n => (hφ n).continuous.comp (continuous_const.prodMk continuous_id)) (fun n x => hφC n t x)
      (hφ1 t ht) (v t)).const_mul _
  have hφ1' : ∀ t ∈ Set.Ioo a s, ∀ x, Tendsto (fun n => φ n (t, x)) atTop (𝓝 1) := fun t ht => hφ1 t (hsub ht)
  have hL := (hsl s hsab).add (tendsto_iter_mul hg2 (ψ := fun n t x => φ n (t, x)) (fun n => (hφ n).continuous) hφC hφ1')
  have hR1 := tendsto_iter_mul hf0 (ψ := fun n t x => φ n (t, x)) (fun n => (hφ n).continuous) hφC hφ1'
  have hR2 := tendsto_iter_mul hf1 (ψ := fun n t x => laplacianScalar (fun y => φ n (t, y)) x) hΔc hΔC
    (fun t _ x => hΔ0 t x)
  have hR3 : ∀ k, Tendsto (fun n => iter a s (fun t x => f2 k t x * partialDerivScalar k (fun y => φ n (t, y)) x)) atTop
      (𝓝 (iter a s fun t x => f2 k t x * 0)) := fun k =>
    tendsto_iter_mul (hf2 k) (ψ := fun n t x => partialDerivScalar k (fun y => φ n (t, y)) x) (fun n => hdc n k)
      (fun n t x => hdC n k t x) (fun t _ x => hd0 k t x)
  have hR := (hsl a ⟨le_rfl, hab.le⟩).add ((hR1.add hR2).add (tendsto_finsetSum Finset.univ fun k _ => hR3 k))
  have hfin := tendsto_nhds_unique (hL.congr key) hR
  simp only [mul_one, mul_zero, iter, integral_zero, Finset.sum_const_zero, add_zero] at hfin
  rw [hfin]
  congr 1
  refine iter_congr ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo le_rfl hsab.2) hFF] with t ht
  filter_upwards [ht] with x hx
  simp only [f0, hx]

end NavierStokesPrevalence.Mollified
