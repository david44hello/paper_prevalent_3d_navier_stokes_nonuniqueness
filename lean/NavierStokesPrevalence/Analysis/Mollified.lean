-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.ForcedHeat
public import NavierStokesPrevalence.Analysis.Recovery
public import NavierStokesPrevalence.Analysis.LocalEnergy
public import NavierStokesPrevalence.Analysis.Mollified.Global
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # The mollified equations -/

namespace Mollified

section
variable {ker : MollifierKernel} {V : ℝ → Space3 → Space3} {D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ} {w0 : EnergySpace} {ε h CV : ℝ}
  {w : ℝ → EnergySpace} {gradW : ℝ → Space3 → Fin 3 → Space3} {p : ℝ → Space3 → ℝ}

lemma flux_apply (t : ℝ) (x : Space3) (i k : Fin 3) :
    flux ker h V D w t x i k = outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k + outerProd ((w t).1 x) (V t x) i k +
      outerProd (V t x) ((w t).1 x) i k + D t x i k := by
  simp only [flux, linFlux]
  ring

/-- The structure of the paper from a weak solution with its energy identity. -/
lemma isRegularizedSolution_of_heatSol (hs : HeatSol ε 1 (flux ker h V D w) w gradW p) (h0 : w ε = w0)
    (he : EnergyEq ε 1 V D w gradW) : IsRegularizedSolution ker V D w0 ε h w gradW p where
  continuous_H := hs.cont
  init_eq := h0
  grad_memLp2 := hs.grad_memLp
  weak_grad := hs.weak_grad
  pressure_memLp2 := hs.pressure
  distributional_eq η h1 h2 h3 := by
    have h4 := hs.eq η h1 h2 h3
    simp only [flux_apply] at h4
    exact h4
  energy_identity t ht := by
    rw [← h0]
    exact he t ht

/-- A regularized solution is a weak solution of the heat equation with its own flux. -/
lemma heatSol_of_isRegularizedSolution (hε : ε < 1) (hh : 0 < h)
    (hVm : AEStronglyMeasurable (fun tx : ℝ × Space3 => V tx.1 tx.2) (stm ε 1))
    (hVb : ∀ t ∈ Set.Icc ε 1, ∀ x, ‖V t x‖ ≤ CV)
    (hD : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => D tx.1 tx.2 i k) 2 (stm ε 1))
    (hr : IsRegularizedSolution ker V D w0 ε h w gradW p) : HeatSol ε 1 (flux ker h V D w) w gradW p where
  cont := hr.continuous_H
  grad_memLp := hr.grad_memLp2
  weak_grad := hr.weak_grad
  pressure := hr.pressure_memLp2
  flux i k := (JM.mul (r := 2) (JM.curve hε hr.continuous_H i) (JM.mollify ker hh hr.continuous_H k)).add
    (JM.linFlux hε hVm hVb hD hr.continuous_H i k)
  eq η h1 h2 h3 := by
    simp only [flux_apply]
    exact hr.distributional_eq η h1 h2 h3

lemma energyEq_of_isRegularizedSolution (hr : IsRegularizedSolution ker V D w0 ε h w gradW p) : EnergyEq ε 1 V D w gradW := by
  intro s hs
  rw [hr.init_eq]
  exact hr.energy_identity s hs

end

lemma exists_nat_time (T₀ T : ℝ) : ∃ N : ℕ, T ≤ T₀ + N + 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (T - T₀)
  exact ⟨N, by linarith⟩

lemma Ioi_eq_iUnion (T₀ : ℝ) : Set.Ioi T₀ = ⋃ N : ℕ, Set.Ioo T₀ (T₀ + N + 1) := by
  ext t
  simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioo]
  refine ⟨fun ht => ?_, fun ⟨_, ht⟩ => ht.1⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (t - T₀)
  exact ⟨N, ht, by linarith⟩

/-- The time support of a test with compact support in `(T₀, ∞) × ℝ³` lies in a bounded interval. -/
lemma exists_support_time {F : Type*} [Zero F] {η : ℝ × Space3 → F} {T₀ : ℝ} (hs : HasCompactSupport η)
    (ht : tsupport η ⊆ Set.Ioi T₀ ×ˢ (Set.univ : Set Space3)) :
    ∃ N : ℕ, tsupport η ⊆ Set.Ioo T₀ (T₀ + N + 1) ×ˢ (Set.univ : Set Space3) := by
  obtain ⟨B, hB⟩ := (hs.isCompact.image continuous_fst).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_time T₀ B
  refine ⟨N + 1, fun tx htx => ⟨⟨(ht htx).1, ?_⟩, trivial⟩⟩
  have h1 : tx.1 ≤ B := hB ⟨tx, htx, rfl⟩
  push_cast
  linarith

lemma setIntegral_Ioi_eq {f : ℝ → ℝ} {T₀ b : ℝ} (hf : ∀ t, t ∉ Set.Ioo T₀ b → f t = 0) :
    ∫ t in Set.Ioi T₀, f t = ∫ t in Set.Ioo T₀ b, f t :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ ht => ht.1) fun t ht => hf t ht.2

end Mollified

open Mollified

/-- Existence on `[ε, 1]` for spatially mollified 3D NS (8) with fixed bounded drift `V` and `L²` forcing `D`. -/
theorem mollified_NS_wellposed_proved : ∀ (ker : MollifierKernel) (V : ℝ → Space3 → Space3) (D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ)
      (ε h : ℝ), 0 < ε → ε < 1 → 0 < h → h ≤ Real.sqrt ε → AEStronglyMeasurable (fun tx : ℝ × Space3 => V tx.1 tx.2)
        ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)) →
      (∃ C_V : ℝ, ∀ t ∈ Set.Icc ε 1, ∀ x : Space3, ‖V t x‖ ≤ C_V) → (∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => D tx.1 tx.2 i k) 2
        ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3))) →
      ∀ w0 : EnergySpace, ∃ (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
          IsRegularizedSolution ker V D w0 ε h w gradW p := by
  intro ker V D ε h _ hε hh _ hVm hVb hD w0
  obtain ⟨CV, hVb⟩ := hVb
  obtain ⟨w, g, p, hs, h0, -, he⟩ := exists_solution (ker := ker) hε hh hVm hVb hD w0
  exact ⟨w, g, p, isRegularizedSolution_of_heatSol hs h0 he⟩

/-- Velocity and a.e.-gradient uniqueness and continuous dependence on `w0 ∈ H` on `[ε, 1]` for fixed `(V, D)`. -/
theorem mollified_NS_unique_and_cont_dep_proved : ∀ (ker : MollifierKernel) (V : ℝ → Space3 → Space3) (D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ)
      (ε h : ℝ), 0 < ε → ε < 1 → 0 < h → h ≤ Real.sqrt ε → AEStronglyMeasurable (fun tx : ℝ × Space3 => V tx.1 tx.2)
        ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)) →
      (∃ C_V : ℝ, ∀ t ∈ Set.Icc ε 1, ∀ x : Space3, ‖V t x‖ ≤ C_V) → (∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => D tx.1 tx.2 i k) 2
        ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3))) →
      (∀ (w0 : EnergySpace) (w₁ w₂ : ℝ → EnergySpace) (g₁ g₂ : ℝ → Space3 → Fin 3 → Space3) (p₁ p₂ : ℝ → Space3 → ℝ),
        IsRegularizedSolution ker V D w0 ε h w₁ g₁ p₁ → IsRegularizedSolution ker V D w0 ε h w₂ g₂ p₂ → (∀ t ∈ Set.Icc ε 1, w₁ t = w₂ t) ∧
        (∀ᵐ tx ∂((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)), g₁ tx.1 tx.2 = g₂ tx.1 tx.2)) ∧
      (∀ (w0_seq : ℕ → EnergySpace) (w0 : EnergySpace) (w_seq : ℕ → ℝ → EnergySpace) (w : ℝ → EnergySpace)
        (g_seq : ℕ → ℝ → Space3 → Fin 3 → Space3) (g : ℝ → Space3 → Fin 3 → Space3) (p_seq : ℕ → ℝ → Space3 → ℝ) (p : ℝ → Space3 → ℝ),
        Filter.Tendsto w0_seq Filter.atTop (nhds w0) → (∀ n, IsRegularizedSolution ker V D (w0_seq n) ε h (w_seq n) (g_seq n) (p_seq n)) →
        IsRegularizedSolution ker V D w0 ε h w g p → (∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc ε 1, ‖w_seq n t - w t‖ < δ) ∧
        Filter.Tendsto (fun n => ∫ t in Set.Ioo ε 1, ∫ x : Space3, ∑ i : Fin 3, ‖g_seq n t x i - g t x i‖ ^ 2) Filter.atTop (nhds 0)) := by
  intro ker V D ε h _ hε hh _ hVm hVb hD
  obtain ⟨CV, hVb⟩ := hVb
  constructor
  · intro w0 w₁ w₂ g₁ g₂ p₁ p₂ h₁ h₂
    exact unique_flux hε hh hVm hVb hD (heatSol_of_isRegularizedSolution hε hh hVm hVb hD h₁)
      (heatSol_of_isRegularizedSolution hε hh hVm hVb hD h₂) (energyEq_of_isRegularizedSolution h₁)
      (energyEq_of_isRegularizedSolution h₂) (h₁.init_eq.trans h₂.init_eq.symm)
  · intro w0_seq w0 w_seq w g_seq g p_seq p hlim hseq hsol
    obtain ⟨r, hr⟩ := hlim.norm.bddAbove_range
    have hrn : ∀ n, ‖w0_seq n‖ ≤ r := fun n => hr ⟨n, rfl⟩
    have hr0 : ‖w0‖ ≤ r := le_of_tendsto hlim.norm (Eventually.of_forall hrn)
    obtain ⟨K, hK, hdep⟩ := exists_dependence_flux ker hε hh hVm hVb hD r
    have hd := fun n => hdep (w_seq n) w (g_seq n) g (p_seq n) p (heatSol_of_isRegularizedSolution hε hh hVm hVb hD (hseq n))
      (heatSol_of_isRegularizedSolution hε hh hVm hVb hD hsol) (energyEq_of_isRegularizedSolution (hseq n))
      (energyEq_of_isRegularizedSolution hsol) (by rw [(hseq n).init_eq]; exact hrn n) (by rw [hsol.init_eq]; exact hr0)
    have hK0 : Tendsto (fun n => K * ‖w_seq n ε - w ε‖ ^ 2) atTop (𝓝 0) := by
      have h1 := ((tendsto_iff_norm_sub_tendsto_zero.1 hlim).pow 2).const_mul K
      simpa [(hseq _).init_eq, hsol.init_eq] using h1
    refine ⟨fun δ hδ => ?_, ?_⟩
    · obtain ⟨N, hN⟩ := eventually_atTop.1 (hK0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ ^ 2)))
      exact ⟨N, fun n hn t ht => lt_of_pow_lt_pow_left₀ 2 hδ.le (((hd n).1 t ht).trans_lt (hN n hn))⟩
    · exact squeeze_zero (fun n => integral_nonneg fun t => integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
        (fun n => (hd n).2) hK0

/-- Global continuation on `[T_0, ∞)` for pure spatially mollified 3D NS (`V = 0, D = 0`). -/
theorem pure_mollified_NS_global_proved : ∀ (ker : MollifierKernel) (T0 h : ℝ), 0 < T0 → 0 < h → ∀ u0 : EnergySpace,
        ∃ (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ), u T0 = u0 ∧ ContinuousOn u (Set.Ici T0) ∧
          (∀ T : ℝ, T0 < T → ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradU tx.1 tx.2 i) 2
              ((volume.restrict (Set.Ioo T0 T)).prod (volume : Measure Space3))) ∧
          (∀ᵐ t ∂(volume.restrict (Set.Ioi T0)), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η → ∫ x : Space3, inner ℝ (gradU t x i) (η x) =
                -(∫ x : Space3, inner ℝ ((u t).1 x) (partialDerivVec i η x))) ∧
          (∀ T : ℝ, T0 < T → MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2 ((volume.restrict (Set.Ioo T0 T)).prod (volume : Measure Space3))) ∧
          (∀ t : ℝ, T0 ≤ t → ‖u t‖ ^ 2 + 2 * ∫ q in Set.Ioo T0 t, ∫ x : Space3, gradNormSq gradU q x ≤ ‖u0‖ ^ 2) ∧ (∀ η : ℝ × Space3 → Space3,
            ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Set.Ioi T0 ×ˢ (Set.univ : Set Space3) → ∫ t in Set.Ioi T0, ∫ x : Space3,
              (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x) - ∑ i : Fin 3, ∑ k : Fin 3,
                    outerProd ((u t).1 x) (mollify ker h (u t).1 x) i k * partialDerivScalar k (fun y => η (t, y) i) x
                - p t x * divVec (fun y => η (t, y)) x) = 0) ∧
          (∀ φ : ℝ × Space3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioi T0 ×ˢ (Set.univ : Set Space3) →
            ∫ t in Set.Ioi T0, ∫ x : Space3, (-(1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 * (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
                + gradNormSq gradU t x * φ (t, x) - ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 + p t x) * inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)) =
              ∫ t in Set.Ioi T0, ∫ x : Space3, (1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 * inner ℝ (mollify ker h (u t).1 x - (u t).1 x)
                    (gradScalar (fun y => φ (t, y)) x)) := by
  intro ker T0 h _ hh u0
  obtain ⟨u, g, p, h0, hsol⟩ := exists_pure_global ker hh T0 u0
  have hlt : ∀ N : ℕ, T0 < T0 + N + 1 := fun N => by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  refine ⟨u, g, p, h0, fun t ht => ?_, fun T hT i => ?_, ?_, fun T hT => ?_, fun t ht => ?_, fun η h1 h2 h3 => ?_,
    fun φ h1 h2 h3 => ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (t - T0)
    have h1 : t < T0 + N + 1 := by linarith
    refine ((hsol N).sol.cont t ⟨ht, h1.le⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Set.Iio (T0 + N + 1), isOpen_Iio, h1, fun s hs => ⟨hs.2, le_of_lt hs.1⟩⟩
  · obtain ⟨N, hN⟩ := exists_nat_time T0 T
    exact ((hsol N).sol.grad_memLp i).mono_measure (stm_mono le_rfl hN)
  · rw [Ioi_eq_iUnion, ae_restrict_iUnion_iff]
    exact fun N => (hsol N).sol.weak_grad
  · obtain ⟨N, hN⟩ := exists_nat_time T0 T
    exact (hsol N).sol.pressure.mono_measure (stm_mono le_rfl hN)
  · obtain ⟨N, hN⟩ := exists_nat_time T0 t
    rw [← h0]
    exact ((hsol N).energy_eq ⟨ht, hN⟩).le
  · obtain ⟨N, hN⟩ := exists_support_time h2 h3
    have h4 := (hsol N).sol.eq η h1 h2 hN
    simp only [flux0_eq] at h4
    rw [setIntegral_Ioi_eq (b := T0 + N + 1) fun t ht => ?_]
    · exact h4
    · simp only [integrand_zero (G := fun t x i k => outerProd ((u t).1 x) (mollify ker h (u t).1 x) i k) (v := u) (p := p) h1
        (notMem_tsupport_of_time hN ht), integral_zero]
  · obtain ⟨N, hN⟩ := exists_support_time h2 h3
    have h4 := (hsol N).local_energy (hlt N) hh h1 h2 hN
    rw [setIntegral_Ioi_eq (b := T0 + N + 1) fun t ht => ?_, setIntegral_Ioi_eq (b := T0 + N + 1) fun t ht => ?_]
    · exact h4
    · refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      obtain ⟨-, -, -, e4⟩ := scalar_derivs_zero h1 (notMem_tsupport_of_time hN ht) x
      dsimp only
      rw [e4, inner_zero_right, mul_zero, Pi.zero_apply]
    · refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      obtain ⟨e1, e2, e3, e4⟩ := scalar_derivs_zero h1 (notMem_tsupport_of_time hN ht) x
      dsimp only
      rw [e1, e2, e3, e4, inner_zero_right, Pi.zero_apply]
      ring

end NavierStokesPrevalence
