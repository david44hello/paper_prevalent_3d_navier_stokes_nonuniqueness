-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.LocalEnergy.Balance
public import NavierStokesPrevalence.Analysis.LocalEnergy.Flux
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # The localized energy identity

The proof tests the equation with `φ u` itself, without a mollification in time. Smooth fields are dense among
the fields with a square-integrable weak gradient (`LocalEnergy.Approx`), so the equation between two times `t` and
`t + h` may be tested with `φ(t) (u(t) + u(t + h))` for almost every `t` (`LocalEnergy.Slab`, `LocalEnergy.Flux`).
Averaging over `t` and letting `h → 0` gives the energy increment (`LocalEnergy.Doubling`, `LocalEnergy.Increment`).
Product rules on each time slice give the stated form (`LocalEnergy.Slice`, `LocalEnergy.Balance`). -/

/-- Localized energy identity for linear parabolic weak solutions with bounded weakly solenoidal drift `B`, `L²` forcing `F`, and `L²` pressure `p`. -/
theorem parabolic_local_energy_identity_proved : ∀ (a b : ℝ) (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3)
      (B : ℝ → Space3 → Space3) (F : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (p : ℝ → Space3 → ℝ), a < b → ContinuousOn u (Set.Icc a b) →
      (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradU tx.1 tx.2 i) 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3))) →
      (∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η → ∫ x : Space3, inner ℝ (gradU t x i) (η x) =
            -(∫ x : Space3, inner ℝ ((u t).1 x) (partialDerivVec i η x))) →
      AEStronglyMeasurable (fun tx : ℝ × Space3 => B tx.1 tx.2) ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) →
      (∃ C_B : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : Space3, ‖B t x‖ ≤ C_B) → (∀ t ∈ Set.Icc a b, ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ →
        ∫ x : Space3, inner ℝ (B t x) (gradScalar φ x) = 0) →
      (∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3))) →
      MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) → (∀ η : ℝ × Space3 → Space3,
        ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Set.Ioo a b ×ˢ (Set.univ : Set Space3) → ∫ t in Set.Ioo a b, ∫ x : Space3,
          (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x) - ∑ i : Fin 3, ∑ k : Fin 3,
                (outerProd ((u t).1 x) (B t x) i k + F t x i k) * partialDerivScalar k (fun y => η (t, y) i) x
            - p t x * divVec (fun y => η (t, y)) x) = 0) →
      ∀ φ : ℝ × Space3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ s ∈ Set.Icc a b, ((1 / 2 : ℝ) * ∫ x : Space3, φ (s, x) * ‖(u s).1 x‖ ^ 2) +
            (∫ t in Set.Ioo a s, ∫ x : Space3, φ (t, x) * gradNormSq gradU t x) =
          ((1 / 2 : ℝ) * ∫ x : Space3, φ (a, x) * ‖(u a).1 x‖ ^ 2) + (∫ t in Set.Ioo a s, ∫ x : Space3, ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 *
                  (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x + inner ℝ (B t x) (gradScalar (fun y => φ (t, y)) x))
                + ∑ i : Fin 3, ∑ k : Fin 3, F t x i k * (φ (t, x) * (gradU t x k) i + ((u t).1 x i) * partialDerivScalar k (fun y => φ (t, y)) x)
                + p t x * inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x))) := by
  intro a b u gradU B F p hab hu hG hwg hBm hBb hBdiv hF hp heq φ hφ hφc s hs
  obtain ⟨C, hB⟩ := hBb
  rcases eq_or_lt_of_le hs.1 with rfl | has
  · simp
  obtain ⟨u_rep, hR, hRu⟩ := LocalEnergy.exists_joint_measurable_rep_of_continuousOn hab
    (continuous_subtype_val.comp_continuousOn hu)
  let R : ℝ × Space3 → Space3 := fun q => u_rep q.1 q.2
  have hRu' : ∀ t ∈ Set.Icc a b, (fun x => R (t, x)) =ᵐ[volume] ((u t).1 : Space3 → Space3) := hRu
  have hle : LocalEnergy.slab a s ≤ LocalEnergy.slab a b := LocalEnergy.slab_mono le_rfl hs.2
  have hres : volume.restrict (Set.Ioo a s) ≤ volume.restrict (Set.Ioo a b) :=
    Measure.restrict_mono (Set.Ioo_subset_Ioo le_rfl hs.2) le_rfl
  have hmcol := fun k => LocalEnergy.memLp_fluxCol (R := R) hR hBm hB hF hp k
  let N : Fin 3 → ℝ × Space3 → Space3 := fun k q => gradU q.1 q.2 k - LocalEnergy.fluxCol R B F p k q
  let G : Fin 3 → ℝ × Space3 → Space3 := fun k q => gradU q.1 q.2 k
  have hNab : ∀ k, MemLp (N k) 2 (LocalEnergy.slab a b) := fun k => (hG k).sub (hmcol k)
  have hN : ∀ k, MemLp (N k) 2 (LocalEnergy.slab a s) := fun k => (hNab k).mono_measure hle
  have hGs : ∀ k, MemLp (G k) 2 (LocalEnergy.slab a s) := fun k => MemLp.mono_measure hle (hG k)
  have hRs : MemLp R 2 (LocalEnergy.slab a s) := MemLp.mono_measure hle hR
  have hmem : ∀ t ∈ Set.Ioo a s, t ∈ Set.Icc a b := fun t ht => ⟨ht.1.le, ht.2.le.trans hs.2⟩
  have hinc := LocalEnergy.energy_increment (u := fun t => (u t).1) hφ hφc has
    ((continuous_subtype_val.comp_continuousOn hu).mono (Set.Icc_subset_Icc le_rfl hs.2)) hRs
    (fun t ht => hRu' t (hmem t ht)) hN hGs
    (LocalEnergy.tested_ae hab hu hR hRu' hG hwg hBm hB hF hp heq hφ hφc hs.2)
  obtain ⟨hdtc, C', hC'⟩ := LocalEnergy.dt_props hφ hφc
  obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ.continuous
  -- integrability in space-time
  have J1 : Integrable (fun q => LocalEnergy.dt φ q * ‖R q‖ ^ 2) (LocalEnergy.slab a s) := by
    refine (LocalEnergy.integrable_inner_L2 (LocalEnergy.memLp_bdd_smul hRs hdtc.aestronglyMeasurable hC') hRs).congr
      (Eventually.of_forall fun q => ?_)
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq]
  have J2 : Integrable (fun q : ℝ × Space3 => φ q * gradNormSq gradU q.1 q.2) (LocalEnergy.slab a s) := by
    simp only [gradNormSq, Finset.mul_sum]
    refine integrable_finsetSum _ fun k _ => ?_
    refine (LocalEnergy.integrable_inner_L2 (LocalEnergy.memLp_bdd_smul (hGs k) hφ.continuous.aestronglyMeasurable hM)
      (hGs k)).congr (Eventually.of_forall fun q => ?_)
    simp only [G, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have J3 : ∀ k, Integrable (fun q => inner ℝ (N k q) (LocalEnergy.dx k φ q • R q + φ q • G k q))
      (LocalEnergy.slab a s) := by
    intro k
    obtain ⟨hdc, D, hD⟩ := LocalEnergy.dx_props hφ hφc k
    exact LocalEnergy.integrable_inner_L2 (hN k) ((LocalEnergy.memLp_bdd_smul hRs hdc.aestronglyMeasurable hD).add
      (LocalEnergy.memLp_bdd_smul (hGs k) hφ.continuous.aestronglyMeasurable hM))
  -- the balance on almost every time slice
  have g1 : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ k, MemLp (fun x => gradU t x k) 2 volume :=
    ae_all_iff.2 fun k => LocalEnergy.ae_memLp_slice (hG k)
  have g2 : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ k,
      MemLp (fun x => LocalEnergy.fluxCol R B F p k (t, x)) 2 volume :=
    ae_all_iff.2 fun k => LocalEnergy.ae_memLp_slice (hmcol k)
  have g3 : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), AEStronglyMeasurable (fun x => B t x) volume := hBm.prodMk_left
  have hslice : ∀ᵐ t ∂(volume.restrict (Set.Ioo a s)), ∫ x : Space3, ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 *
          (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x + inner ℝ (B t x) (gradScalar (fun y => φ (t, y)) x))
        + ∑ i : Fin 3, ∑ k : Fin 3, F t x i k *
            (φ (t, x) * (gradU t x k) i + ((u t).1 x i) * partialDerivScalar k (fun y => φ (t, y)) x)
        + p t x * inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)) =
      ((1 / 2 : ℝ) * (∫ x, LocalEnergy.dt φ (t, x) * ‖R (t, x)‖ ^ 2) + ∫ x, φ (t, x) * gradNormSq gradU t x) -
        ∑ k, ∫ x, inner ℝ (N k (t, x)) (LocalEnergy.dx k φ (t, x) • R (t, x) + φ (t, x) • G k (t, x)) := by
    filter_upwards [ae_mono hres g1, ae_mono hres g2, ae_mono hres g3, ae_mono hres hwg,
      ae_restrict_mem measurableSet_Ioo] with t k1 k2 k3 k4 ht
    have hR1 := hRu' t (hmem t ht)
    have hbal := LocalEnergy.slice_balance (Lp.memLp (u t).1) k1 k4 (u t).2
      (LocalEnergy.isSmoothCompactScalar_slice hφ hφc t) k3 (hB t (hmem t ht)) (hBdiv t (hmem t ht))
      (χ := fun x => LocalEnergy.dt φ (t, x)) (C' := C')
      (hdtc.comp (Continuous.prodMk_right t)).aestronglyMeasurable (fun x => hC' (t, x)) (f := F t) (π := p t)
      (m := fun k x => LocalEnergy.fluxCol R B F p k (t, x)) k2 (by
        filter_upwards [hR1] with x hx k v
        rw [LocalEnergy.inner_fluxCol, hx])
    refine hbal.trans ?_
    congr 1
    · congr 2
      refine integral_congr_ae ?_
      filter_upwards [hR1] with x hx
      rw [hx]
    · refine Finset.sum_congr rfl fun k _ => integral_congr_ae ?_
      filter_upwards [hR1] with x hx
      rw [hx]
      rfl
  rw [integral_congr_ae hslice]
  have K1 : Integrable (fun t => (1 / 2 : ℝ) * ∫ x, LocalEnergy.dt φ (t, x) * ‖R (t, x)‖ ^ 2)
      (volume.restrict (Set.Ioo a s)) := J1.integral_prod_left.const_mul _
  have K2 : Integrable (fun t => ∫ x, φ (t, x) * gradNormSq gradU t x) (volume.restrict (Set.Ioo a s)) :=
    J2.integral_prod_left
  have K3 : ∀ k, Integrable (fun t => ∫ x, inner ℝ (N k (t, x))
      (LocalEnergy.dx k φ (t, x) • R (t, x) + φ (t, x) • G k (t, x))) (volume.restrict (Set.Ioo a s)) := fun k =>
    (J3 k).integral_prod_left
  have K12 : Integrable (fun t => (1 / 2 : ℝ) * (∫ x, LocalEnergy.dt φ (t, x) * ‖R (t, x)‖ ^ 2) +
      ∫ x, φ (t, x) * gradNormSq gradU t x) (volume.restrict (Set.Ioo a s)) := K1.add K2
  rw [integral_sub K12 (integrable_finsetSum _ fun k _ => K3 k), integral_add K1 K2, integral_const_mul,
    integral_finsetSum _ fun k _ => K3 k]
  have P1 : ∫ q, LocalEnergy.dt φ q * ‖R q‖ ^ 2 ∂(LocalEnergy.slab a s) =
      ∫ t in Set.Ioo a s, ∫ x, LocalEnergy.dt φ (t, x) * ‖R (t, x)‖ ^ 2 := integral_prod _ J1
  have P3 : ∀ k, ∫ q, inner ℝ (N k q) (LocalEnergy.dx k φ q • R q + φ q • G k q) ∂(LocalEnergy.slab a s) =
      ∫ t in Set.Ioo a s, ∫ x, inner ℝ (N k (t, x))
        (LocalEnergy.dx k φ (t, x) • R (t, x) + φ (t, x) • G k (t, x)) := fun k => integral_prod _ (J3 k)
  rw [P1, Finset.sum_congr rfl fun k _ => P3 k] at hinc
  linarith

end NavierStokesPrevalence
