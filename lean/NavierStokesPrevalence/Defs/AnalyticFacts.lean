-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-!
# Analytic facts used in the proofs

The proofs use the facts below through two structures and the statement `BrouwerNoRetraction`. The folder
`Analysis` constructs the constants and the pressure map and proves all other fields. No compared statement
takes them as a hypothesis.
-/

/-- Local energy inequality on open positive times `(0, ∞) × ℝ³` (for tests vanishing near `t = 0`). -/
def SatisfiesLocalEnergyInequalityPos (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ) : Prop := ∀ φ : ℝ × Space3 → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3) → (∀ t : ℝ, 0 < t → ∀ x : Space3, 0 ≤ φ (t, x)) →
    ∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3, (-(1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 * (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
        + gradNormSq gradU t x * φ (t, x) - ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 + p t x) * inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)) ≤ 0

/-- Brouwer's no-retraction theorem (1911) on the closed unit ball of a nontrivial finite-dimensional real normed space (applied to
  `Fin m → F` with the maximum of the norms `lyapNorm`, when this space is nontrivial). -/
def BrouwerNoRetraction : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] (r : E → E),
    ContinuousOn r (Metric.closedBall (0 : E) 1) → (∀ x ∈ Metric.closedBall (0 : E) 1, ‖r x‖ = 1) → (∀ x ∈ Metric.sphere (0 : E) 1, r x = x) → False

/-- The facts on spectral theory, the drift semigroup and the forced heat equation that Sections 3 to 6 use. `heatFacts` proves all of them. -/
structure HeatAndFredholmFacts where
  /-- For a strongly continuous semigroup `T` with `T(1) - T0` compact and `‖T0‖ ≤ e^{-1/4}`: countable exceptional set `specRadii` such that every `a > -1/4` with `exp a ∉ specRadii` gives a split. -/
  analytic_fredholm_riesz : ∀ (T : ℝ → EnergySpace →L[ℝ] EnergySpace) (T0 : EnergySpace →L[ℝ] EnergySpace), T 0 = ContinuousLinearMap.id ℝ EnergySpace →
      (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → T (τ₁ + τ₂) = (T τ₁).comp (T τ₂)) → (∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0)) →
      ‖T0‖ ≤ Real.exp (-(1 : ℝ) / 4) → IsCompactOperator (T 1 - T0) → ∃ specRadii : Set ℝ, specRadii.Countable ∧
        ∀ a : ℝ, -(1 : ℝ) / 4 < a → Real.exp a ∉ specRadii → ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
            (_ : FiniteDimensional ℝ F) (embed : F →ₗᵢ[ℝ] EnergySpace) (Q : EnergySpace →L[ℝ] F) (L : F →L[ℝ] F) (C_slow delta0 C_exp gamma_exp : ℝ),
            0 < C_slow ∧ 0 < delta0 ∧ 0 < C_exp ∧ 0 < gamma_exp ∧ (∀ f : F, Q (embed f) = f) ∧
            (∀ τ : ℝ, 0 ≤ τ → ∀ u : EnergySpace, T τ (embed (Q u)) = embed (Q (T τ u))) ∧ (∀ (n : ℕ) (u : EnergySpace),
              ‖T (n : ℝ) (u - embed (Q u))‖ ≤ C_slow * Real.exp ((a - delta0) * (n : ℝ)) * ‖u‖) ∧
            (∀ (τ : ℝ), 0 ≤ τ → ∀ (f : F), T τ (embed f) = embed (NormedSpace.exp (τ • L) f)) ∧ (∀ (r : ℝ), 0 ≤ r → ∀ f : F,
              ‖NormedSpace.exp ((-r) • (L - a • ContinuousLinearMap.id ℝ F)) f‖ ≤ C_exp * Real.exp (-gamma_exp * r) * ‖f‖)
  /-- Decomposition `(T_0, K)` for smooth decaying `U` obeying decay, compactness, compatibility, and physical-time linearized equation laws. -/
  heat_drift_kernel : ∀ (U : Space3 → Space3), ContDiff ℝ ∞ U → (∃ C_U : ℝ, 0 < C_U ∧ ∀ y : Space3, ‖U y‖ ≤ C_U / (1 + ‖y‖)) →
      ∃ (T0 : ℝ → EnergySpace →L[ℝ] EnergySpace) (K : ℝ → EnergySpace →L[ℝ] EnergySpace) (C_K : ℝ), 0 < C_K ∧
        T0 0 = ContinuousLinearMap.id ℝ EnergySpace ∧ (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → T0 (τ₁ + τ₂) = (T0 τ₁).comp (T0 τ₂)) ∧
        (∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T0 τ u) (Set.Ici 0)) ∧ (∀ τ : ℝ, 0 ≤ τ → ‖T0 τ‖ ≤ Real.exp (-τ / 4)) ∧
        (∀ h : ℝ, 0 < h → IsCompactOperator (K h)) ∧ ContinuousOn K (Set.Ioi 0) ∧ (∀ s t : ℝ, 0 ≤ s → 0 < t → K (s + t) = (T0 s).comp (K t)) ∧
        (∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * Real.exp (-h / 4) * (Real.exp h - 1) ^ (-(1 : ℝ) / 2)) ∧ (∀ (T : ℝ → EnergySpace →L[ℝ] EnergySpace),
          (∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0)) → (∀ τ : ℝ, 0 ≤ τ → ∀ u : EnergySpace,
            T τ u = T0 τ u - ∫ r in Set.Ioo (0 : ℝ) τ, K (τ - r) (T r u)) →
          ∀ (u : EnergySpace) (S : ℝ), 1 < S → SatisfiesForcedHeatEq 1 S (fun s y i k =>
                outerProd ((Real.sqrt s)⁻¹ • U ((Real.sqrt s)⁻¹ • y)) ((Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • y)) i k +
                outerProd ((Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • y)) ((Real.sqrt s)⁻¹ • U ((Real.sqrt s)⁻¹ • y)) i k)
              (fun s x => (Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • x)))
  /-- Volterra equation on `H`: its solution is a strongly continuous semigroup `T(τ)` with `T(1) - T_0(1)` compact. -/
  volterra_compact_semigroup : ∀ (T0 K : ℝ → EnergySpace →L[ℝ] EnergySpace) (C_K : ℝ), 0 < C_K → T0 0 = ContinuousLinearMap.id ℝ EnergySpace →
      (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → T0 (τ₁ + τ₂) = (T0 τ₁).comp (T0 τ₂)) → (∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T0 τ u) (Set.Ici 0)) →
      (∀ τ : ℝ, 0 ≤ τ → ‖T0 τ‖ ≤ Real.exp (-τ / 4)) → (∀ h : ℝ, 0 < h → IsCompactOperator (K h)) → ContinuousOn K (Set.Ioi 0) →
      (∀ s t : ℝ, 0 ≤ s → 0 < t → K (s + t) = (T0 s).comp (K t)) →
      (∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * Real.exp (-h / 4) * (Real.exp h - 1) ^ (-(1 : ℝ) / 2)) → ∃ T : ℝ → EnergySpace →L[ℝ] EnergySpace,
        T 0 = ContinuousLinearMap.id ℝ EnergySpace ∧ (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → T (τ₁ + τ₂) = (T τ₁).comp (T τ₂)) ∧
        (∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0)) ∧ (∀ τ : ℝ, 0 ≤ τ → ∀ u : EnergySpace,
          T τ u = T0 τ u - ∫ r in Set.Ioo (0 : ℝ) τ, K (τ - r) (T r u)) ∧
        IsCompactOperator (T 1 - T0 1)
  /-- Weak-to-mild semigroup representation `X(s) = T(log(s/r)) X(r)` for `0 < r ≤ s` with `σ ≤ r, s ≤ S`. -/
  linearized_mild_uniqueness : ∀ (U : Space3 → Space3) (T : ℝ → EnergySpace →L[ℝ] EnergySpace),
      ContDiff ℝ ∞ U → (∃ C_U : ℝ, 0 < C_U ∧ ∀ y : Space3, ‖U y‖ ≤ C_U / (1 + ‖y‖)) → T 0 = ContinuousLinearMap.id ℝ EnergySpace →
      (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → T (τ₁ + τ₂) = (T τ₁).comp (T τ₂)) → (∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0)) →
      (∀ (u : EnergySpace) (S : ℝ), 1 < S → SatisfiesForcedHeatEq 1 S (fun s y i k =>
            outerProd ((Real.sqrt s)⁻¹ • U ((Real.sqrt s)⁻¹ • y)) ((Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • y)) i k +
            outerProd ((Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • y)) ((Real.sqrt s)⁻¹ • U ((Real.sqrt s)⁻¹ • y)) i k)
          (fun s x => (Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • x))) →
      ∀ (σ S : ℝ) (zH : ℝ → EnergySpace), 0 ≤ σ → σ < S → S ≤ 1 → ContinuousOn zH (Set.Icc σ S) → SatisfiesForcedHeatEq σ S (fun s y i k =>
            outerProd ((Real.sqrt s)⁻¹ • U ((Real.sqrt s)⁻¹ • y)) ((zH s).1 y) i k +
            outerProd ((zH s).1 y) ((Real.sqrt s)⁻¹ • U ((Real.sqrt s)⁻¹ • y)) i k)
          (fun s y => (zH s).1 y) →
        ∃ (X : ℝ → EnergySpace), (∀ s ∈ Set.Icc σ S, 0 < s → ((X s).1 : Space3 → Space3) =ᵐ[volume] fun y => Real.sqrt s • (zH s).1 (Real.sqrt s • y)) ∧
          (∀ r s : ℝ, σ < r → r ≤ s → s ≤ S → X s = T (Real.log (s / r)) (X r)) ∧ (0 < σ → ∀ s ∈ Set.Icc σ S, X s = T (Real.log (s / σ)) (X σ))
  /-- `C([σ, S]; H)` recovery, weak `L²` spatial gradient, and heat energy bound. -/
  C_heat : ℝ
  C_heat_pos : 0 < C_heat
  forced_heat_liouville : ∀ (σ S d C_poly : ℝ) (G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (z : ℝ → Space3 → Space3) (z_init : EnergySpace),
      0 ≤ σ → σ < S → S ≤ 1 → 0 < d → d < 1 → 0 ≤ C_poly → (∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => G tx.1 tx.2 i k) 2
        ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3))) →
      SatisfiesForcedHeatEq σ S G z → (∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R →
        ∫ y in Metric.ball (0 : Space3) R, ‖z s y‖ ^ 2 ≤ (C_poly * (1 + R ^ d)) ^ 2) →
      (∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η → ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ (z s y) (η y)) (Set.Icc σ S) ∧
        ∫ y : Space3, inner ℝ (z σ y) (η y) = ∫ y : Space3, inner ℝ (z_init.1 y) (η y)) →
      ∃ (zH : ℝ → EnergySpace) (gradZ : ℝ → Space3 → Fin 3 → Space3), ContinuousOn zH (Set.Icc σ S) ∧ zH σ = z_init ∧
        (∀ s ∈ Set.Icc σ S, ((zH s).1 : Space3 → Space3) =ᵐ[volume] z s) ∧ (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradZ tx.1 tx.2 i) 2
          ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3))) ∧
        (∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η → ∫ y : Space3, inner ℝ (gradZ s y i) (η y) =
              -(∫ y : Space3, inner ℝ ((zH s).1 y) (partialDerivVec i η y))) ∧
        (∀ s ∈ Set.Icc σ S, ‖zH s‖ ^ 2 + ∫ r in Set.Ioo σ s, ∫ y : Space3, gradNormSq gradZ r y ≤
            ‖z_init‖ ^ 2 + C_heat * ∫ r in Set.Ioo σ s, ∫ y : Space3, tensorNormSq (G r y))
  /-- Orthogonal-test separation in `H` by smooth compactly supported solenoidal fields. -/
  solenoidal_tests_separate : ∀ u : EnergySpace, (∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η → ∫ y : Space3, inner ℝ (u.1 y) (η y) = 0) → u = 0
  /-- For weakly divergence-free slices of growth `R^d`, `d < 1`, with continuous pairings: joint a.e. strongly measurable space-time representative agreeing a.e. on every slice `s ∈ [σ, S]`. -/
  weyl_liouville_joint_measurable : ∀ (σ S d C_poly : ℝ) (z : ℝ → Space3 → Space3), 0 ≤ σ → σ < S → 0 < d → d < 1 → 0 ≤ C_poly →
      (∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R → MemLp (z s) 2 (volume.restrict (Metric.ball (0 : Space3) R))) →
      (∀ s ∈ Set.Icc σ S, ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ → ∫ y : Space3, inner ℝ (z s y) (gradScalar φ y) = 0) →
      (∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R → ∫ y in Metric.ball (0 : Space3) R, ‖z s y‖ ^ 2 ≤ (C_poly * (1 + R ^ d)) ^ 2) →
      (∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η → ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ (z s y) (η y)) (Set.Icc σ S)) →
      ∃ z_meas : ℝ → Space3 → Space3, AEStronglyMeasurable (fun tx : ℝ × Space3 => z_meas tx.1 tx.2)
          ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)) ∧
        ∀ s ∈ Set.Icc σ S, z_meas s =ᵐ[volume] z s
/-- The facts on the mollified equations, the pressure, interpolation, local energy and compactness that Sections 4 to 6 use. `mollifiedFacts` proves all of them. -/
structure MollifiedNSFacts where
  /-- Existence on `[ε, 1]` for spatially mollified 3D NS (8) with fixed bounded drift `V` and `L²` forcing `D`. -/
  mollified_NS_wellposed : ∀ (ker : MollifierKernel) (V : ℝ → Space3 → Space3) (D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ)
      (ε h : ℝ), 0 < ε → ε < 1 → 0 < h → h ≤ Real.sqrt ε → AEStronglyMeasurable (fun tx : ℝ × Space3 => V tx.1 tx.2)
        ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)) →
      (∃ C_V : ℝ, ∀ t ∈ Set.Icc ε 1, ∀ x : Space3, ‖V t x‖ ≤ C_V) → (∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => D tx.1 tx.2 i k) 2
        ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3))) →
      ∀ w0 : EnergySpace, ∃ (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
          IsRegularizedSolution ker V D w0 ε h w gradW p
  /-- Global continuation on `[T_0, ∞)` for pure spatially mollified 3D NS (`V = 0, D = 0`). -/
  pure_mollified_NS_global : ∀ (ker : MollifierKernel) (T0 h : ℝ), 0 < T0 → 0 < h → ∀ u0 : EnergySpace,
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
                    (gradScalar (fun y => φ (t, y)) x))
  /-- Compactness on `(0, ∞) × ℝ³` yielding positive-time distributional NS and local energy inequality before initial trace/extension. -/
  leray_hopf_compactness : ∀ (u_seq : ℕ → ℝ → EnergySpace) (grad_seq : ℕ → ℝ → Space3 → Fin 3 → Space3) (p_seq : ℕ → ℝ → Space3 → ℝ),
      (∀ (δ T : ℝ), 0 < δ → δ < T → ∃ K0 : ℕ, (∀ k ≥ K0, ∀ φ : EnergySpace, ContinuousOn (fun t : ℝ => inner ℝ (u_seq k t) φ) (Set.Icc δ T)) ∧
          (∀ k ≥ K0, ∀ᵐ t ∂(volume.restrict (Set.Ioo δ T)), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
              ∫ x : Space3, inner ℝ (grad_seq k t x i) (η x) = -(∫ x : Space3, inner ℝ ((u_seq k t).1 x) (partialDerivVec i η x))) ∧
          (∃ M_T : ℝ, ∀ k ≥ K0, ∀ t ∈ Set.Icc δ T, ‖u_seq k t‖ ≤ M_T) ∧ (∃ G_T : ℝ, ∀ k ≥ K0, ∀ i : Fin 3,
            MemLp (fun tx : ℝ × Space3 => grad_seq k tx.1 tx.2 i) 2 ((volume.restrict (Set.Ioo δ T)).prod (volume : Measure Space3)) ∧
            ∫ tx in (Set.Ioo δ T ×ˢ (Set.univ : Set Space3)), ‖grad_seq k tx.1 tx.2 i‖ ^ 2 ≤ G_T) ∧
          (∃ P_T : ℝ, ∀ k ≥ K0, MemLp (fun tx : ℝ × Space3 => p_seq k tx.1 tx.2) ((5 : ℝ≥0∞) / 3)
              ((volume.restrict (Set.Ioo δ T)).prod (volume : Measure Space3)) ∧
            ∫ tx in (Set.Ioo δ T ×ˢ (Set.univ : Set Space3)),
              |p_seq k tx.1 tx.2| ^ ((5 : ℝ) / 3) ≤ P_T) ∧
          (∀ η : Space3 → Space3, IsSmoothCompactVec η → ∀ ε_eq : ℝ, 0 < ε_eq → ∃ ρ_eq : ℝ, 0 < ρ_eq ∧
              ∀ k ≥ K0, ∀ s ∈ Set.Icc δ T, ∀ t ∈ Set.Icc δ T, |s - t| < ρ_eq →
                |(∫ x : Space3, inner ℝ ((u_seq k s).1 x) (η x)) - (∫ x : Space3, inner ℝ ((u_seq k t).1 x) (η x))| < ε_eq)) →
      (∀ T : ℝ, 0 < T → ∃ (M0 G0 P0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < T → ∃ K0 : ℕ, ∀ k ≥ K0, (∀ t ∈ Set.Icc δ T, ‖u_seq k t‖ ≤ M0) ∧ (∀ i : Fin 3,
              ∫ tx in (Set.Ioo δ T ×ˢ (Set.univ : Set Space3)), ‖grad_seq k tx.1 tx.2 i‖ ^ 2 ≤ G0) ∧
            (∫ tx in (Set.Ioo δ T ×ˢ (Set.univ : Set Space3)),
              |p_seq k tx.1 tx.2| ^ ((5 : ℝ) / 3) ≤ P0)) →
      (∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3) →
        Filter.Tendsto (fun k =>
          ∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3, (-inner ℝ ((u_seq k t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
              - ∑ i : Fin 3, ∑ m : Fin 3, outerProd ((u_seq k t).1 x) ((u_seq k t).1 x) i m * partialDerivScalar m (fun y => η (t, y) i) x
              - p_seq k t x * divVec (fun y => η (t, y)) x))
          Filter.atTop (nhds 0)) →
      (∀ φ : ℝ × Space3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3) →
        (∀ t : ℝ, 0 < t → ∀ x : Space3, 0 ≤ φ (t, x)) → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ k ≥ N, ∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3,
            (-(1 / 2 : ℝ) * ‖(u_seq k t).1 x‖ ^ 2 * (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
              + gradNormSq (grad_seq k) t x * φ (t, x) - ((1 / 2 : ℝ) * ‖(u_seq k t).1 x‖ ^ 2 + p_seq k t x) *
                  inner ℝ ((u_seq k t).1 x) (gradScalar (fun y => φ (t, y)) x)) ≤ δ) →
      ∃ (sub : ℕ → ℕ), StrictMono sub ∧ ∃ (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
          (∀ t : ℝ, 0 < t → ∀ φ : EnergySpace, Filter.Tendsto (fun k => inner ℝ (u_seq (sub k) t) φ) Filter.atTop (nhds (inner ℝ (u t) φ))) ∧
          (∀ φ : EnergySpace, ContinuousOn (fun t : ℝ => inner ℝ (u t) φ) (Set.Ioi 0)) ∧
          (∀ T : ℝ, 0 < T → ∃ M_T : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, ‖u t‖ ≤ M_T) ∧ (∀ T : ℝ, 0 < T → ∀ i : Fin 3,
            MemLp (fun tx : ℝ × Space3 => gradU tx.1 tx.2 i) 2 (SpaceTimeMeasure T)) ∧
          IsWeakSpatialGrad u gradU ∧ (∀ T : ℝ, 0 < T → MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) ((5 : ℝ≥0∞) / 3) (SpaceTimeMeasure T)) ∧
          SatisfiesDistributionalNS u p ∧ SatisfiesLocalEnergyInequalityPos u gradU p
  /-- The local energy inequality at positive times and the strong initial value give the global energy inequality and the local one down to `t = 0`. -/
  energy_extension_to_zero : ∀ (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ) (u_in : EnergySpace),
      (∀ φ : EnergySpace, ContinuousOn (fun t : ℝ => inner ℝ (u t) φ) (Set.Ioi 0)) → Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds u_in) →
      (∀ T : ℝ, 0 < T → ∃ M_T : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, ‖u t‖ ≤ M_T) → (∀ T : ℝ, 0 < T → ∀ i : Fin 3,
        MemLp (fun tx : ℝ × Space3 => gradU tx.1 tx.2 i) 2 (SpaceTimeMeasure T)) →
      IsWeakSpatialGrad u gradU → (∀ T : ℝ, 0 < T → MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) ((5 : ℝ≥0∞) / 3) (SpaceTimeMeasure T)) →
      SatisfiesDistributionalNS u p → SatisfiesLocalEnergyInequalityPos u gradU p → SatisfiesGlobalEnergyInequality u gradU u_in ∧
      SatisfiesLocalEnergyInequality u gradU p u_in
  /-- Velocity and a.e.-gradient uniqueness and continuous dependence on `w0 ∈ H` on `[ε, 1]` for fixed `(V, D)`. -/
  mollified_NS_unique_and_cont_dep : ∀ (ker : MollifierKernel) (V : ℝ → Space3 → Space3) (D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ)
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
        Filter.Tendsto (fun n => ∫ t in Set.Ioo ε 1, ∫ x : Space3, ∑ i : Fin 3, ‖g_seq n t x i - g t x i‖ ^ 2) Filter.atTop (nhds 0))
  /-- A pressure map on tensors with components in `L²` or `L^{5/3}`: bounds in both spaces, a bound far from the source, linearity a.e., and continuity for weak convergence in space-time `L²`. For a flux and a pressure in `L²` of a finite time strip it gives the pressure of weak solutions. Nothing is said about other tensors. -/
  rieszPressure : (Space3 → Fin 3 → Fin 3 → ℝ) → (Space3 → ℝ)
  C_CZ2 : ℝ
  C_CZ2_pos : 0 < C_CZ2
  C_CZ53 : ℝ
  C_CZ53_pos : 0 < C_CZ53
  C_CZ_far : ℝ
  C_CZ_far_pos : 0 < C_CZ_far
  rieszPressure_L2 : ∀ F : Space3 → Fin 3 → Fin 3 → ℝ, (∀ i k : Fin 3, MemLp (fun x : Space3 => F x i k) 2 (volume : Measure Space3)) →
      MemLp (rieszPressure F) 2 (volume : Measure Space3) ∧ ∫ x : Space3, (rieszPressure F x) ^ 2 ≤ C_CZ2 * ∫ x : Space3, tensorNormSq (F x)
  rieszPressure_L53 : ∀ F : Space3 → Fin 3 → Fin 3 → ℝ, (∀ i k : Fin 3, MemLp (fun x : Space3 => F x i k) ((5 : ℝ≥0∞) / 3) (volume : Measure Space3)) →
      MemLp (rieszPressure F) ((5 : ℝ≥0∞) / 3) (volume : Measure Space3) ∧ ∫ x : Space3, |rieszPressure F x| ^ ((5 : ℝ) / 3) ≤
        C_CZ53 * ∫ x : Space3, (tensorNormSq (F x)) ^ ((5 : ℝ) / 6)
  rieszPressure_far : ∀ (R : ℝ) (F : Space3 → Fin 3 → Fin 3 → ℝ), 0 < R →
      (∀ i k : Fin 3, MemLp (fun x : Space3 => F x i k) ((5 : ℝ≥0∞) / 3) (volume : Measure Space3)) →
      (∀ x ∈ Metric.ball (0 : Space3) (2 * R), ∀ i k : Fin 3, F x i k = 0) →
      IntegrableOn (fun y : Space3 => ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (F y))) (Metric.ball (0 : Space3) (2 * R))ᶜ →
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Space3) R)),
        |rieszPressure F x| ≤ C_CZ_far * ∫ y in (Metric.ball (0 : Space3) (2 * R))ᶜ, ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (F y))
  rieszPressure_add : ∀ F₁ F₂ : Space3 → Fin 3 → Fin 3 → ℝ, (∀ i k : Fin 3, MemLp (fun x : Space3 => F₁ x i k) 2 volume ∨
        MemLp (fun x : Space3 => F₁ x i k) ((5 : ℝ≥0∞) / 3) volume) →
      (∀ i k : Fin 3, MemLp (fun x : Space3 => F₂ x i k) 2 volume ∨ MemLp (fun x : Space3 => F₂ x i k) ((5 : ℝ≥0∞) / 3) volume) →
      rieszPressure (fun x i k => F₁ x i k + F₂ x i k) =ᵐ[volume] fun x => rieszPressure F₁ x + rieszPressure F₂ x
  rieszPressure_smul : ∀ (c0 : ℝ) (F : Space3 → Fin 3 → Fin 3 → ℝ), (∀ i k : Fin 3, MemLp (fun x : Space3 => F x i k) 2 volume ∨
        MemLp (fun x : Space3 => F x i k) ((5 : ℝ≥0∞) / 3) volume) →
      rieszPressure (fun x i k => c0 * F x i k) =ᵐ[volume] fun x => c0 * rieszPressure F x
  rieszPressure_weak_L2 : ∀ (F_seq : ℕ → ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (F : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (a b : ℝ), a < b →
      (∀ n i k, MemLp (fun tx : ℝ × Space3 => F_seq n tx.1 tx.2 i k) 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3))) →
      (∀ i k, MemLp (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3))) →
      (∀ (i k : Fin 3) (φ : ℝ × Space3 → ℝ), MemLp φ 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) →
        Filter.Tendsto (fun n => ∫ t in Set.Ioo a b, ∫ x : Space3, F_seq n t x i k * φ (t, x))
          Filter.atTop (nhds (∫ t in Set.Ioo a b, ∫ x : Space3, F t x i k * φ (t, x)))) →
      ∀ φ : ℝ × Space3 → ℝ, MemLp φ 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) →
        Filter.Tendsto (fun n => ∫ t in Set.Ioo a b, ∫ x : Space3, rieszPressure (F_seq n t) x * φ (t, x))
          Filter.atTop (nhds (∫ t in Set.Ioo a b, ∫ x : Space3, rieszPressure (F t) x * φ (t, x)))
  pressure_eq_riesz : ∀ (a b : ℝ) (u : ℝ → EnergySpace) (F : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (p : ℝ → Space3 → ℝ), a < b →
      (∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3))) →
      MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) → (∀ η : ℝ × Space3 → Space3,
        ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Set.Ioo a b ×ˢ (Set.univ : Set Space3) → ∫ t in Set.Ioo a b, ∫ x : Space3,
          (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x) - ∑ i : Fin 3, ∑ k : Fin 3,
                F t x i k * partialDerivScalar k (fun y => η (t, y) i) x
            - p t x * divVec (fun y => η (t, y)) x) = 0) →
      ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), p t =ᵐ[volume] rieszPressure (F t)
  /-- Localized energy identity for linear parabolic weak solutions with bounded weakly solenoidal drift `B`, `L²` forcing `F`, and `L²` pressure `p`. -/
  parabolic_local_energy_identity : ∀ (a b : ℝ) (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3)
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
                + p t x * inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)))
  /-- 3D Gagliardo--Nirenberg--Sobolev interpolation `L^∞_t L²_x ∩ L²_t H¹_x ↪ L^{10/3}_{t,x}`. -/
  C_GN : ℝ
  C_GN_pos : 0 < C_GN
  gagliardo_nirenberg_3d_ball : ∀ (a b R E0 G0 : ℝ) (u : ℝ → Space3 → Space3) (gradU : ℝ → Space3 → Fin 3 → Space3), a < b → 0 < R → 0 ≤ E0 → 0 ≤ G0 →
      AEStronglyMeasurable (fun tx : ℝ × Space3 => u tx.1 tx.2) ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Metric.ball (0 : Space3) R))) →
      (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradU tx.1 tx.2 i) 2
        ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Metric.ball (0 : Space3) R)))) →
      (∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η → tsupport η ⊆ Metric.ball (0 : Space3) R →
          ∫ x : Space3, inner ℝ (gradU t x i) (η x) = -(∫ x : Space3, inner ℝ (u t x) (partialDerivVec i η x))) →
      (∀ t ∈ Set.Ioo a b, MemLp (u t) 2 (volume.restrict (Metric.ball (0 : Space3) R)) ∧ ∫ x in Metric.ball (0 : Space3) R, ‖u t x‖ ^ 2 ≤ E0) →
      (∫ t in Set.Ioo a b, ∫ x in Metric.ball (0 : Space3) R, gradNormSq gradU t x ≤ G0) → MemLp (fun tx : ℝ × Space3 => u tx.1 tx.2) ((10 : ℝ≥0∞) / 3)
        ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Metric.ball (0 : Space3) R))) ∧
      ∫ t in Set.Ioo a b, ∫ x in Metric.ball (0 : Space3) R, ‖u t x‖ ^ ((10 : ℝ) / 3) ≤ C_GN * E0 ^ ((2 : ℝ) / 3) * (G0 + R ^ (-(2 : ℝ)) * (b - a) * E0)
  gagliardo_nirenberg_3d_global : ∀ (a b E0 G0 : ℝ) (u : ℝ → EnergySpace) (u_rep : ℝ → Space3 → Space3) (gradU : ℝ → Space3 → Fin 3 → Space3),
      a < b → 0 ≤ E0 → 0 ≤ G0 → ContinuousOn u (Set.Icc a b) → AEStronglyMeasurable (fun tx : ℝ × Space3 => u_rep tx.1 tx.2)
        ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) →
      (∀ t ∈ Set.Icc a b, u_rep t =ᵐ[volume] (u t).1) → (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradU tx.1 tx.2 i) 2
        ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3))) →
      (∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η → ∫ x : Space3, inner ℝ (gradU t x i) (η x) =
            -(∫ x : Space3, inner ℝ ((u t).1 x) (partialDerivVec i η x))) →
      (∀ t ∈ Set.Ioo a b, ‖u t‖ ^ 2 ≤ E0) → (∫ t in Set.Ioo a b, ∫ x : Space3, gradNormSq gradU t x ≤ G0) →
      MemLp (fun tx : ℝ × Space3 => u_rep tx.1 tx.2) ((10 : ℝ≥0∞) / 3) ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) ∧
      ∫ t in Set.Ioo a b, ∫ x : Space3, ‖u_rep t x‖ ^ ((10 : ℝ) / 3) ≤ C_GN * E0 ^ ((2 : ℝ) / 3) * G0
  /-- Local Aubin--Lions / Rellich--Kondrachov compactness on varying intervals `[σ_j, S_j] ⊆ [0, 1]`.
  In this statement every spatial test field `η`, in the hypotheses and in the conclusion, ranges over all smooth compactly supported vector
  fields (`IsSmoothCompactVec`). Its divergence is unrestricted, unlike in the smaller class `IsSmoothCompactSolenoidal`. The last hypothesis
  includes equicontinuity in time of the pairings with `η`. The step `ρ_eq` may depend on `η` and `ε_eq` but not on `j`, so one `ρ_eq` serves
  every `z_j` on its own interval `[σ_j, S_j]`. -/
  local_aubin_lions_compactness : ∀ (σ_seq S_seq : ℕ → ℝ) (σ S : ℝ) (z_seq : ℕ → ℝ → Space3 → Space3) (g_seq : ℕ → ℝ → Space3 → Fin 3 → Space3),
      (∀ j, 0 ≤ σ_seq j ∧ σ_seq j ≤ S_seq j ∧ S_seq j ≤ 1) → Filter.Tendsto σ_seq Filter.atTop (nhds σ) → Filter.Tendsto S_seq Filter.atTop (nhds S) →
      (∀ j R, 0 < R → AEStronglyMeasurable (fun tx : ℝ × Space3 => z_seq j tx.1 tx.2)
          ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume.restrict (Metric.ball (0 : Space3) R))) ∧
        (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => g_seq j tx.1 tx.2 i) 2
          ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume.restrict (Metric.ball (0 : Space3) R))))) →
      (∀ j, ∀ᵐ s ∂(volume.restrict (Set.Ioo (σ_seq j) (S_seq j))), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
          ∫ y : Space3, inner ℝ (g_seq j s y i) (η y) = -(∫ y : Space3, inner ℝ (z_seq j s y) (partialDerivVec i η y))) →
      (∀ R : ℝ, 0 < R → ∃ M_R : ℝ, ∀ j, (∀ s ∈ Set.Icc (σ_seq j) (S_seq j), MemLp (z_seq j s) 2 (volume.restrict (Metric.ball (0 : Space3) R)) ∧
          ∫ y in Metric.ball (0 : Space3) R, ‖z_seq j s y‖ ^ 2 ≤ M_R) ∧
        ∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y in Metric.ball (0 : Space3) R, gradNormSq (g_seq j) s y ≤ M_R) →
      (∀ η : Space3 → Space3, IsSmoothCompactVec η → (∀ j, ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ (z_seq j s y) (η y))
          (Set.Icc (σ_seq j) (S_seq j))) ∧
        ∀ ε_eq : ℝ, 0 < ε_eq → ∃ ρ_eq : ℝ, 0 < ρ_eq ∧ ∀ j, ∀ s ∈ Set.Icc (σ_seq j) (S_seq j), ∀ t ∈ Set.Icc (σ_seq j) (S_seq j),
            |s - t| < ρ_eq →
              |(∫ y : Space3, inner ℝ (z_seq j s y) (η y)) - (∫ y : Space3, inner ℝ (z_seq j t y) (η y))| < ε_eq) →
      ∃ (sub : ℕ → ℕ), StrictMono sub ∧ ∃ (z : ℝ → Space3 → Space3) (gradZ : ℝ → Space3 → Fin 3 → Space3), (∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R →
            MemLp (z s) 2 (volume.restrict (Metric.ball (0 : Space3) R))) ∧
          (∀ R : ℝ, 0 < R → MemLp (fun tx : ℝ × Space3 => z tx.1 tx.2) 2
              ((volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R)))) ∧
          (∀ R : ℝ, 0 < R → ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradZ tx.1 tx.2 i) 2
              ((volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R)))) ∧
          (∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η → ∫ y : Space3, inner ℝ (gradZ s y i) (η y) =
                -(∫ y : Space3, inner ℝ (z s y) (partialDerivVec i η y))) ∧
          (∀ η : Space3 → Space3, IsSmoothCompactVec η → ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ (z s y) (η y)) (Set.Icc σ S) ∧
            ∀ (s_seq : ℕ → ℝ) (s : ℝ), (∀ j, s_seq j ∈ Set.Icc (σ_seq (sub j)) (S_seq (sub j))) → Filter.Tendsto s_seq Filter.atTop (nhds s) →
              Filter.Tendsto (fun j => ∫ y : Space3, inner ℝ (z_seq (sub j) (s_seq j) y) (η y))
                Filter.atTop (nhds (∫ y : Space3, inner ℝ (z s y) (η y)))) ∧
          (∀ R : ℝ, 0 < R → Filter.Tendsto (fun j =>
              ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
                ‖(if s ∈ Set.Icc (σ_seq (sub j)) (S_seq (sub j)) then z_seq (sub j) s y else 0) - (if s ∈ Set.Icc σ S then z s y else 0)‖ ^ 2)
              Filter.atTop (nhds 0)) ∧
          (∀ (R : ℝ), 0 < R → ∀ (i : Fin 3) (φ : ℝ × Space3 → Space3), MemLp φ 2 ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
              (volume.restrict (Metric.ball (0 : Space3) R))) →
            Filter.Tendsto (fun j =>
              ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R, inner ℝ
                  (if s ∈ Set.Ioo (σ_seq (sub j)) (S_seq (sub j)) then g_seq (sub j) s y i else 0) (φ (s, y)))
              Filter.atTop (nhds (∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
                inner ℝ (if s ∈ Set.Ioo σ S then gradZ s y i else 0) (φ (s, y)))))

end NavierStokesPrevalence
