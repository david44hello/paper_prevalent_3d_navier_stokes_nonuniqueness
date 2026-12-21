-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-!
# Prevalent Nonuniqueness and Infinite-Dimensional Solution Sets for Unforced 3D Navier--Stokes

Shared definitions for all 15 statements of the v2 paper (3 unconditional supporting results and
12 conditional PDE theorems taking combinations of the explicit theorem parameters
`CIJPProfileData`, `GeneralHeatAndFredholmInputs`, `GeneralMollifiedNSInputs`, and
`BrouwerNoRetraction`, with zero custom axioms). In `RegistryChallenge.lean`, the 15 intentional
proof openings follow these definitions.
-/

/-! ## Euclidean 3-Space, Smooth Compact Tests, and Differential Operators -/
/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)
/-- The real Hilbert space `L²(ℝ³; ℝ³)` of square-integrable vector fields. -/
abbrev L2Field : Type := MeasureTheory.Lp Space3 2 (volume : Measure Space3)
/-- Smooth (`C^∞`) compactly supported scalar test functions on `ℝ³`. -/
def IsSmoothCompactScalar (φ : Space3 → ℝ) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ
/-- Smooth (`C^∞`) compactly supported vector test functions on `ℝ³`. -/
def IsSmoothCompactVec (η : Space3 → Space3) : Prop := ContDiff ℝ ∞ η ∧ HasCompactSupport η
/-- Coordinate basis vector `e_i` in `ℝ³`. -/
noncomputable def basis3 (i : Fin 3) : Space3 := EuclideanSpace.single i (1 : ℝ)
/-- Partial derivative `∂_i f(x)` of a scalar function on `ℝ³`. -/
noncomputable def partialDerivScalar (i : Fin 3) (φ : Space3 → ℝ) (x : Space3) : ℝ := fderiv ℝ φ x (basis3 i)
/-- Partial derivative `∂_i v(x)` of a vector field on `ℝ³`. -/
noncomputable def partialDerivVec (i : Fin 3) (v : Space3 → Space3) (x : Space3) : Space3 := fderiv ℝ v x (basis3 i)
/-- Gradient `∇φ(x)` of a scalar function on `ℝ³`. -/
noncomputable def gradScalar (φ : Space3 → ℝ) (x : Space3) : Space3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => partialDerivScalar i φ x)
/-- Spatial divergence `div v(x) = ∑_i ∂_i v_i(x)` of a vector field on `ℝ³`. -/
noncomputable def divVec (v : Space3 → Space3) (x : Space3) : ℝ := ∑ i : Fin 3, partialDerivScalar i (fun y => v y i) x
/-- Standard three-dimensional cross product `a × b` on `ℝ³`. -/
noncomputable def cross3 (a b : Space3) : Space3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i =>
    match i with
    | ⟨0, _⟩ => a 1 * b 2 - a 2 * b 1
    | ⟨1, _⟩ => a 2 * b 0 - a 0 * b 2
    | ⟨2, _⟩ => a 0 * b 1 - a 1 * b 0
/-- Standard three-dimensional curl `(∇ × v)(x)` on `ℝ³`. -/
noncomputable def curlVec (v : Space3 → Space3) (x : Space3) : Space3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i =>
    match i with
    | ⟨0, _⟩ =>
        partialDerivScalar 1 (fun y => v y 2) x - partialDerivScalar 2 (fun y => v y 1) x
    | ⟨1, _⟩ =>
        partialDerivScalar 2 (fun y => v y 0) x - partialDerivScalar 0 (fun y => v y 2) x
    | ⟨2, _⟩ =>
        partialDerivScalar 0 (fun y => v y 1) x - partialDerivScalar 1 (fun y => v y 0) x
/-- Spatial Laplacian `Δφ(x) = ∑_i ∂_i² φ(x)` of a scalar function on `ℝ³`. -/
noncomputable def laplacianScalar (φ : Space3 → ℝ) (x : Space3) : ℝ := divVec (gradScalar φ) x
/-- Componentwise spatial Laplacian `Δv(x)` of a vector field on `ℝ³`. -/
noncomputable def laplacianVec (v : Space3 → Space3) (x : Space3) : Space3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i =>
    laplacianScalar (fun y => v y i) x
/-- Smooth compactly supported divergence-free vector test functions on `ℝ³`. -/
def IsSmoothCompactSolenoidal (η : Space3 → Space3) : Prop := IsSmoothCompactVec η ∧ ∀ x : Space3, divVec η x = 0
/-- Tensor product `(v ⊗ w)_{ik} = v_i w_k`. -/
def outerProd (v w : Space3) (i k : Fin 3) : ℝ := v i * w k
/-! ## The Solenoidal Energy Space `H = L²_σ(ℝ³)` -/
/-- Distributional divergence-free condition in `L²(ℝ³; ℝ³)`: `∫ ⟨u(x), ∇φ(x)⟩ dx = 0` for all `φ ∈ C_c^∞(ℝ³)`. -/
def IsWeaklyDivFree (u : L2Field) : Prop := ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ → ∫ x : Space3, inner ℝ (u x) (gradScalar φ x) = 0
/-- Helper: `gradScalar φ` is continuous for smooth `φ : ℝ³ → ℝ`. -/
lemma continuous_gradScalar_of_smooth {φ : Space3 → ℝ} (hφ : ContDiff ℝ ∞ φ) : Continuous (gradScalar φ) := by
  have hf : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hcomp : ∀ i : Fin 3, Continuous (fun x : Space3 => partialDerivScalar i φ x) := by
    intro i
    exact (ContinuousLinearMap.apply ℝ ℝ (basis3 i)).continuous.comp hf
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi hcomp)
lemma hasCompactSupport_gradScalar {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) : HasCompactSupport (gradScalar φ) := by
  refine HasCompactSupport.of_support_subset_isCompact hφ.2.isCompact ?_
  intro x hx
  by_contra hnot
  have hopen : IsOpen (tsupport φ)ᶜ := isClosed_tsupport φ |>.isOpen_compl
  have heq : φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [hopen.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hfd : fderiv ℝ φ x = 0 := by
    rw [heq.fderiv_eq]
    exact fderiv_const_apply (0 : ℝ)
  apply hx
  ext i
  change partialDerivScalar i φ x = 0
  simp [partialDerivScalar, hfd]
lemma integrable_inner_gradScalar (u : L2Field) {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) :
    Integrable (fun x : Space3 => inner ℝ (u x) (gradScalar φ x)) := by
  have hg : MemLp (gradScalar φ) 2 volume := (continuous_gradScalar_of_smooth hφ.1).memLp_of_hasCompactSupport (hasCompactSupport_gradScalar hφ)
  have hL2 : Integrable (fun x : Space3 => inner ℝ (u x) ((hg.toLp (gradScalar φ)) x)) := L2.integrable_inner u (hg.toLp (gradScalar φ))
  refine hL2.congr ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]
/-- The real subspace `H = L²_σ(ℝ³)` of square-integrable divergence-free velocity fields. -/
def SolenoidalSubmodule : Submodule ℝ L2Field where
  carrier := { u : L2Field | IsWeaklyDivFree u }
  zero_mem' := by
    intro φ _
    have h0 : (fun x : Space3 => inner ℝ ((0 : L2Field) x) (gradScalar φ x)) =ᵐ[volume] (fun _ : Space3 => (0 : ℝ)) := by
      filter_upwards [Lp.coeFn_zero Space3 2 (volume : Measure Space3)] with x hx
      rw [hx, Pi.zero_apply, inner_zero_left]
    rw [integral_congr_ae h0, integral_zero]
  add_mem' := by
    intro u v hu hv φ hφ
    have hadd : (fun x : Space3 => inner ℝ ((u + v : L2Field) x) (gradScalar φ x)) =ᵐ[volume] (fun x : Space3 =>
            inner ℝ (u x) (gradScalar φ x) + inner ℝ (v x) (gradScalar φ x)) := by
      filter_upwards [Lp.coeFn_add u v] with x hx
      rw [hx, Pi.add_apply, inner_add_left]
    rw [integral_congr_ae hadd, integral_add (integrable_inner_gradScalar u hφ) (integrable_inner_gradScalar v hφ), hu φ hφ, hv φ hφ, add_zero]
  smul_mem' := by
    intro c u hu φ hφ
    have hsmul : (fun x : Space3 => inner ℝ ((c • u : L2Field) x) (gradScalar φ x)) =ᵐ[volume]
          (fun x : Space3 => c * inner ℝ (u x) (gradScalar φ x)) := by
      filter_upwards [Lp.coeFn_smul c u] with x hx
      rw [hx, Pi.smul_apply, real_inner_smul_left]
    rw [integral_congr_ae hsmul, integral_const_mul, hu φ hφ, mul_zero]
/-- The real Hilbert space `H = L²_σ(ℝ³)` of divergence-free finite-energy velocity fields. -/
abbrev EnergySpace : Type := ↥SolenoidalSubmodule
/-- Borel measurable structure on the real Hilbert space `H = L²_σ(ℝ³)`. -/
noncomputable instance instMeasurableSpaceEnergySpace : MeasurableSpace EnergySpace := borel EnergySpace
instance instBorelSpaceEnergySpace : BorelSpace EnergySpace := ⟨rfl⟩
/-! ## Spatial Translation `τ_x ψ = ψ(· - x)` on `L²(ℝ³)` and `H` -/
/-- Spatial translation `τ_x u` on `L²(ℝ³; ℝ³)`, obeying `(τ_x u)(y) = u(y - x)` for a.e. `y`. -/
noncomputable def tauL2 (x : Space3) (u : L2Field) : L2Field := (Lp.memLp u |>.comp_measurePreserving (measurePreserving_sub_right volume x)).toLp
    (fun y => u (y - x))
lemma tauL2_ae (x : Space3) (u : L2Field) : (tauL2 x u : Space3 → Space3) =ᵐ[volume] fun y => u (y - x) := MemLp.coeFn_toLp _
lemma isWeaklyDivFree_tauL2 (x : Space3) {u : L2Field} (hu : IsWeaklyDivFree u) : IsWeaklyDivFree (tauL2 x u) := by
  intro φ hφ
  have h1 : (fun y : Space3 => inner ℝ ((tauL2 x u) y) (gradScalar φ y)) =ᵐ[volume] (fun y : Space3 => inner ℝ (u (y - x)) (gradScalar φ y)) := by
    filter_upwards [tauL2_ae x u] with y hy
    simp [hy]
  rw [integral_congr_ae h1]
  have hshift : ∫ y : Space3, inner ℝ (u (y - x)) (gradScalar φ y) = ∫ z : Space3, inner ℝ (u z) (gradScalar φ (z + x)) := by
    simpa [sub_eq_add_neg, add_assoc] using (integral_sub_right_eq_self (μ := (volume : Measure Space3))
        (fun y : Space3 => inner ℝ (u (y - x)) (gradScalar φ y)) (-x)).symm
  rw [hshift]
  let ψ : Space3 → ℝ := fun z => φ (z + x)
  have hψ_smooth : ContDiff ℝ ∞ ψ := hφ.1.comp (contDiff_id.add contDiff_const)
  have hψ_supp : HasCompactSupport ψ := by
    have heq : ψ = φ ∘ Homeomorph.addRight x := rfl
    rw [heq]
    exact hφ.2.comp_homeomorph (Homeomorph.addRight x)
  have hgrad : ∀ z : Space3, gradScalar φ (z + x) = gradScalar ψ z := by
    intro z
    ext i
    change fderiv ℝ φ (z + x) (basis3 i) = fderiv ℝ (fun w => φ (w + x)) z (basis3 i)
    have hfd : fderiv ℝ (fun w => φ (w + x)) z = fderiv ℝ φ (z + x) := by
      simpa using fderiv_comp_add_right (f := φ) x
    simp [hfd]
  simp_rw [hgrad]
  exact hu ψ ⟨hψ_smooth, hψ_supp⟩
/-- Spatial translation `τ_x ψ` on `H = L²_σ(ℝ³)` (a.e. equal to `y ↦ ψ(y - x)`). -/
noncomputable def tauH (x : Space3) (ψ : EnergySpace) : EnergySpace :=
  ⟨tauL2 x ψ.1, show IsWeaklyDivFree (tauL2 x ψ.1) from isWeaklyDivFree_tauL2 x ψ.2⟩
/-! ## Centered Background Bound (Eq. (2)), Support, Smoothness Off Origin, and Prevalence -/
/-- Explicit bound `C` in the centered background condition (Eq. (2)): `r⁻³ ∫_{B_r(x)} |g|² ≤ C` for all `0 < r ≤ 1`. -/
def CenteredBoundVal (g : EnergySpace) (x : Space3) (C : ℝ) : Prop := ∀ r : ℝ, 0 < r → r ≤ 1 →
    r ^ (-(3 : ℝ)) * ∫ y in Metric.ball x r, ‖(g.1 : Space3 → Space3) y‖ ^ 2 ≤ C
/-- The centered background condition (Eq. (2)): `sup_{0 < r ≤ 1} r⁻³ ∫_{B_r(x)} |g|² < ∞`. -/
def CenteredBound (g : EnergySpace) (x : Space3) : Prop := ∃ C : ℝ, CenteredBoundVal g x C
/-- Essential support of `Ψ ∈ H` lies strictly inside the open ball `B_η(0)`: there exists `0 < r < η` such that `Ψ` vanishes a.e. outside `B_r(0)`. -/
def HasSupportStrictlyInBall (Ψ : EnergySpace) (η : ℝ) : Prop := ∃ r : ℝ, 0 < r ∧ r < η ∧
    ∀ᵐ x : Space3, x ∉ Metric.ball (0 : Space3) r → (Ψ.1 : Space3 → Space3) x = 0
/-- `ψ ∈ H` has a representative smooth away from the origin with topological support contained in the open ball `B_η(0)` and agreeing with `U0` on a
  punctured neighborhood of the origin (when applied to `c.U0` from `CIJPProfileData`, `U0` is homogeneous of degree `-1` and nonzero somewhere off
  `0`). -/
def SmoothOffOriginCoreSupportedIn (ψ : EnergySpace) (U0 : Space3 → Space3) (η : ℝ) : Prop := ∃ f : Space3 → Space3,
    (∀ᵐ x : Space3, (ψ.1 : Space3 → Space3) x = f x) ∧ ContDiffOn ℝ ∞ f ({(0 : Space3)}ᶜ) ∧ tsupport f ⊆ Metric.ball (0 : Space3) η ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Space3, x ∈ Metric.ball (0 : Space3) δ → x ≠ 0 → f x = U0 x
/-- A Borel probability measure on `H` with compact support (`∃ K` compact with `μ(Kᶜ) = 0`). -/
def IsCompactlySupportedProb (μ : Measure EnergySpace) : Prop := IsProbabilityMeasure μ ∧ ∃ K : Set EnergySpace, IsCompact K ∧ μ Kᶜ = 0
/-- Haar-null subset of `H` (Hunt--Sauer--Yorke 1992): contained in a Borel set `E` for which a compactly supported Borel probability measure `μ`
  satisfies `μ(E + h) = 0` for every `h ∈ H`. -/
def IsHaarNull (S : Set EnergySpace) : Prop := ∃ E : Set EnergySpace, S ⊆ E ∧ MeasurableSet E ∧ ∃ μ : Measure EnergySpace, IsCompactlySupportedProb μ ∧
      ∀ h : EnergySpace, μ ((fun u : EnergySpace => u + h) '' E) = 0
/-- Witnessed Haar-null subset: explicitly exposes the compactly supported probability measure `μ`. -/
def IsHaarNullWitnessed (S : Set EnergySpace) (μ : Measure EnergySpace) : Prop := IsCompactlySupportedProb μ ∧
    ∃ E : Set EnergySpace, S ⊆ E ∧ MeasurableSet E ∧ ∀ h : EnergySpace, μ ((fun u : EnergySpace => u + h) '' E) = 0
/-- A subset of `H` is prevalent if its complement is Haar null. -/
def IsPrevalent (S : Set EnergySpace) : Prop := IsHaarNull Sᶜ
/-- A subset of `H` is prevalent with an explicit compactly supported probability measure witness `μ`. -/
def IsPrevalentWitnessed (S : Set EnergySpace) (μ : Measure EnergySpace) : Prop := IsHaarNullWitnessed Sᶜ μ
/-- The closed unit cube `[0, 1]³ ⊂ ℝ³`. -/
def unitCube3 : Set Space3 := { x : Space3 | ∀ i : Fin 3, x i ∈ Set.Icc (0 : ℝ) 1 }
/-- Pushforward of Lebesgue measure restricted to `[0, 1]³` under `x ↦ τ_x ψ`. -/
noncomputable def translationCubeMeasure (ψ : EnergySpace) : Measure EnergySpace := Measure.map (fun x : Space3 => tauH x ψ) (volume.restrict unitCube3)
/-! ## Global Suitable Leray--Hopf Solutions and Space-Time Solution Sets -/
/-- Space-time Lebesgue measure on `(0, T) × ℝ³`. -/
noncomputable def SpaceTimeMeasure (T : ℝ) : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo (0 : ℝ) T)).prod (volume : Measure Space3)
/-- The space-time Hilbert/metric space `L²((0, T) × ℝ³; ℝ³)`. -/
abbrev SpaceTimeL2 (T : ℝ) : Type := MeasureTheory.Lp Space3 2 (SpaceTimeMeasure T)
/-- Time derivative `∂_t φ(t, x)` of a scalar space-time test function. -/
noncomputable def timeDerivScalar (φ : ℝ × Space3 → ℝ) (t : ℝ) (x : Space3) : ℝ := deriv (fun s : ℝ => φ (s, x)) t
/-- Time derivative `∂_t η(t, x)` of a vector space-time test function. -/
noncomputable def timeDerivVec (η : ℝ × Space3 → Space3) (t : ℝ) (x : Space3) : Space3 := deriv (fun s : ℝ => η (s, x)) t
/-- Weak spatial gradient compatibility: for a common conull set of positive times `t > 0`, for every coordinate `i : Fin 3` and every compact smooth
  vector test `η`, `∫ ⟨∂_i u(t, x), η(x)⟩ dx = - ∫ ⟨u(t, x), ∂_i η(x)⟩ dx`. -/
def IsWeakSpatialGrad (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3) : Prop := ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
    ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η → ∫ x : Space3, inner ℝ (gradU t x i) (η x) =
        -(∫ x : Space3, inner ℝ ((u t).1 x) (partialDerivVec i η x))
/-- Spatial gradient energy density `|∇u(t, x)|² = ∑_i ‖∂_i u(t, x)‖²`. -/
noncomputable def gradNormSq (gradU : ℝ → Space3 → Fin 3 → Space3) (t : ℝ) (x : Space3) : ℝ := ∑ i : Fin 3, ‖gradU t x i‖ ^ 2
/-- Distributional unforced 3D Navier--Stokes equation (1) on `(0, ∞) × ℝ³`: `∂_t u - Δu + div(u ⊗ u) + ∇p = 0`, `div u = 0`. -/
def SatisfiesDistributionalNS (u : ℝ → EnergySpace) (p : ℝ → Space3 → ℝ) : Prop := ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
    tsupport η ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3) → ∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3,
      (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x) - ∑ i : Fin 3, ∑ k : Fin 3,
            outerProd ((u t).1 x) ((u t).1 x) i k * partialDerivScalar k (fun y => η (t, y) i) x
        - p t x * divVec (fun y => η (t, y)) x) = 0
/-- Global energy inequality from initial datum `u_in` for all `t > 0`, and for Lebesgue-almost every `s > 0` and all `t ≥ s`. -/
def SatisfiesGlobalEnergyInequality (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3) (u_in : EnergySpace) : Prop := (∀ t : ℝ, 0 < t →
    ‖u t‖ ^ 2 + 2 * ∫ q in Set.Ioo (0 : ℝ) t, (∫ x : Space3, gradNormSq gradU q x) ≤ ‖u_in‖ ^ 2) ∧
  (∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ t : ℝ, s ≤ t → ‖u t‖ ^ 2 + 2 * ∫ q in Set.Ioc s t, (∫ x : Space3, gradNormSq gradU q x) ≤ ‖u s‖ ^ 2)
/-- Local energy inequality in distributions, including compactly supported nonnegative tests reaching `t = 0`: `(∂_t - Δ)(½ |u|²) + |∇u|² + div((½ |u|²
  + p) u) ≤ 0`. -/
def SatisfiesLocalEnergyInequality (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ) (u_in : EnergySpace) : Prop :=
  ∀ φ : ℝ × Space3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ t : ℝ, 0 ≤ t → ∀ x : Space3, 0 ≤ φ (t, x)) → ∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3,
      (-(1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 * (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x) + gradNormSq gradU t x * φ (t, x)
        - ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 + p t x) * inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)) ≤
      (1 / 2 : ℝ) * ∫ x : Space3, ‖(u_in.1 : Space3 → Space3) x‖ ^ 2 * φ (0, x)
/-- Local energy inequality on open positive times `(0, ∞) × ℝ³` (for tests vanishing near `0`). -/
def SatisfiesLocalEnergyInequalityPos (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ) : Prop := ∀ φ : ℝ × Space3 → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3) → (∀ t : ℝ, 0 < t → ∀ x : Space3, 0 ≤ φ (t, x)) →
    ∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3, (-(1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 * (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
        + gradNormSq gradU t x * φ (t, x) - ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 + p t x) * inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)) ≤ 0
/-- A global suitable Leray--Hopf solution of unforced 3D NS (1) with strong right-hand trace `u(t) → u_in` as `t ↓ 0`. -/
structure IsGlobalSuitableLerayHopfSolution (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3)
    (p : ℝ → Space3 → ℝ) (u_in : EnergySpace) : Prop where
  weakContinuous : ∀ φ : EnergySpace, ContinuousOn (fun t : ℝ => inner ℝ (u t) φ) (Set.Ioi 0)
  strongInitialTrace : Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds u_in)
  locallyBoundedEnergy : ∀ T : ℝ, 0 < T → ∃ M : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, ‖u t‖ ≤ M
  gradMemLp2 : ∀ T : ℝ, 0 < T → ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradU tx.1 tx.2 i) 2 (SpaceTimeMeasure T)
  weakGrad : IsWeakSpatialGrad u gradU
  pressureMemLp53 : ∀ T : ℝ, 0 < T → MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) ((5 : ℝ≥0∞) / 3) (SpaceTimeMeasure T)
  distributionalNS : SatisfiesDistributionalNS u p
  globalEnergy : SatisfiesGlobalEnergyInequality u gradU u_in
  localEnergy : SatisfiesLocalEnergyInequality u gradU p u_in
/-- `S_T(v)`: restrictions to `(0, T)` of all global suitable Leray--Hopf solutions from `v`, viewed inside the metric space `L²((0, T) × ℝ³)` via
  iterated a.e. section equality. -/
def SolutionSetOn (T : ℝ) (v : EnergySpace) : Set (SpaceTimeL2 T) := { U : SpaceTimeL2 T |
      ∃ (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ), IsGlobalSuitableLerayHopfSolution u gradU p v ∧
        ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)), ∀ᵐ x : Space3, U (t, x) = (u t).1 x }
/-- Initial datum `v ∈ H` admits a single continuum-indexed family (`b ∈ [-1, 1]`) of global suitable Leray--Hopf solutions that are pairwise distinct
  on every initial interval `(0, T)`. -/
def HasContinuumSolutions (v : EnergySpace) : Prop := ∃ (u : Set.Icc (-1 : ℝ) 1 → ℝ → EnergySpace)
    (gradU : Set.Icc (-1 : ℝ) 1 → ℝ → Space3 → Fin 3 → Space3) (p : Set.Icc (-1 : ℝ) 1 → ℝ → Space3 → ℝ),
    (∀ b, IsGlobalSuitableLerayHopfSolution (u b) (gradU b) (p b) v) ∧ (∀ T : ℝ, 0 < T → ∀ b b' : Set.Icc (-1 : ℝ) 1, b ≠ b' →
      ∃ t ∈ Set.Ioo (0 : ℝ) T, u b t ≠ u b' t)
/-- Initial datum `v ∈ H` admits at most one global suitable Leray--Hopf velocity for `t > 0` (uniqueness among all Leray--Hopf velocities implies
  `HasUniqueSolution v`, so its subset inherits Haar nullity). -/
def HasUniqueSolution (v : EnergySpace) : Prop := ∀ (u₁ : ℝ → EnergySpace) (gradU₁ : ℝ → Space3 → Fin 3 → Space3) (p₁ : ℝ → Space3 → ℝ)
    (u₂ : ℝ → EnergySpace) (gradU₂ : ℝ → Space3 → Fin 3 → Space3) (p₂ : ℝ → Space3 → ℝ), IsGlobalSuitableLerayHopfSolution u₁ gradU₁ p₁ v →
    IsGlobalSuitableLerayHopfSolution u₂ gradU₂ p₂ v → ∀ t : ℝ, 0 < t → u₁ t = u₂ t
/-- Initial datum `v ∈ H` has infinite Hausdorff dimension of `S_T(v)` in `L²((0, T) × ℝ³)` for every finite initial interval `(0, T)`. -/
def HasInfiniteDimSolutions (v : EnergySpace) : Prop := ∀ T : ℝ, 0 < T → dimH (SolutionSetOn T v) = ⊤
/-! ## Cited Input: Cadiot--Ionescu--Jia--Palasek (CIJP) Self-Similar Profile and Unstable Mode -/
/-- Spatial divergence `(div B)_i(x) = ∑_k ∂_k B_{ik}(x)` of a 3×3 tensor field `B`. -/
noncomputable def divTensor (B : Space3 → Fin 3 → Fin 3 → ℝ) (x : Space3) : Space3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i =>
    ∑ k : Fin 3, partialDerivScalar k (fun y => B y i k) x
/-- Cited self-similar profile and unstable mode from Cadiot--Ionescu--Jia--Palasek (2026), Prop. 1.2, Lem. 2.10, (2.89)--(2.91). -/
structure CIJPProfileData where
  /-- Smooth solenoidal self-similar Navier--Stokes profile `U : ℝ³ → ℝ³`. -/
  U : Space3 → Space3
  /-- Smooth solenoidal unstable linear eigenfunction `Φ : ℝ³ → ℝ³`. -/
  Phi : Space3 → Space3
  /-- Smooth off-zero solenoidal homogeneous degree `-1` leading field `U_0 : ℝ³ → ℝ³`. -/
  U0 : Space3 → Space3
  /-- Associated pointwise scalar pressure fields for `u_*` and linearized `X_1` (no separate smoothness or `MemLp` binder; gradients enter the
    pointwise equations below). -/
  PStar : Space3 → ℝ
  PPhi : Space3 → ℝ
  /-- Real unstable growth exponent `λ ∈ [0.23, 0.24]`. -/
  lam : ℝ
  /-- `0.23 ≤ λ ≤ 0.24` (CIJP Proposition 1.2). -/
  lam_bounds : (23 / 100 : ℝ) ≤ lam ∧ lam ≤ (24 / 100 : ℝ)
  /-- `U` is smooth and divergence-free on `ℝ³`. -/
  U_smooth : ContDiff ℝ ∞ U
  U_div_free : ∀ y : Space3, divVec U y = 0
  /-- `Φ` is smooth, divergence-free, and has strictly positive `L²` mass on some ball `B_R` (`R ≥ 1`). -/
  Phi_smooth : ContDiff ℝ ∞ Phi
  Phi_div_free : ∀ y : Space3, divVec Phi y = 0
  Phi_nontrivial : ∃ R : ℝ, 1 ≤ R ∧ 0 < ∫ y in Metric.ball (0 : Space3) R, ‖Phi y‖ ^ 2
  /-- `U_0` is smooth off the origin, nonzero at some point off the origin, divergence-free off the origin, and homogeneous of degree `-1`. -/
  U0_smooth_off_zero : ContDiffOn ℝ ∞ U0 ({(0 : Space3)}ᶜ)
  U0_nonzero : ∃ x : Space3, x ≠ 0 ∧ U0 x ≠ 0
  U0_div_free_off_zero : ∀ x : Space3, x ≠ 0 → divVec U0 x = 0
  U0_homog_neg_one : ∀ t : ℝ, 0 < t → ∀ x : Space3, x ≠ 0 → U0 (t • x) = t⁻¹ • U0 x
  /-- Pointwise bound `|U_0(x)| ≤ C_0 / |x|` on `ℝ³ \ {0}`. -/
  U0_bound : ∃ C0 : ℝ, 0 < C0 ∧ ∀ x : Space3, x ≠ 0 → ‖U0 x‖ ≤ C0 * ‖x‖⁻¹
  /-- Self-similar 3D Navier--Stokes equation for `u_*(t, x) = t^{-1/2} U(x/√t)` (CIJP (2.91), using pointwise pressure gradient). -/
  uStar_solves_NS : ∀ t : ℝ, 0 < t → ∀ x : Space3, deriv (fun s => (Real.sqrt s)⁻¹ • U ((Real.sqrt s)⁻¹ • x)) t
      - laplacianVec (fun y => (Real.sqrt t)⁻¹ • U ((Real.sqrt t)⁻¹ • y)) x + divTensor (fun y =>
          outerProd ((Real.sqrt t)⁻¹ • U ((Real.sqrt t)⁻¹ • y)) ((Real.sqrt t)⁻¹ • U ((Real.sqrt t)⁻¹ • y))) x
      + gradScalar (fun y => t⁻¹ * PStar ((Real.sqrt t)⁻¹ • y)) x = 0
  /-- Linearized Navier--Stokes equation at `u_*` for `X_1(t, x) = t^{λ - 1/2} Φ(x/√t)` (CIJP (2.91), using pointwise pressure gradient). -/
  XMode_solves_linear : ∀ t : ℝ, 0 < t → ∀ x : Space3, deriv (fun s => s ^ (lam - (1 / 2 : ℝ)) • Phi ((Real.sqrt s)⁻¹ • x)) t
      - laplacianVec (fun y => t ^ (lam - (1 / 2 : ℝ)) • Phi ((Real.sqrt t)⁻¹ • y)) x + divTensor (fun y => fun i k =>
          outerProd ((Real.sqrt t)⁻¹ • U ((Real.sqrt t)⁻¹ • y)) (t ^ (lam - (1 / 2 : ℝ)) • Phi ((Real.sqrt t)⁻¹ • y)) i k +
          outerProd (t ^ (lam - (1 / 2 : ℝ)) • Phi ((Real.sqrt t)⁻¹ • y)) ((Real.sqrt t)⁻¹ • U ((Real.sqrt t)⁻¹ • y)) i k) x
      + gradScalar (fun y => t ^ (lam - 1) * PPhi ((Real.sqrt t)⁻¹ • y)) x = 0
  /-- Far-field decay `|U(y) - U_0(y)| ≤ C |y|⁻³` for `|y| ≥ 1`, hence `U - U_0 ∈ L²(ℝ³)`. -/
  diff_decay : ∃ C : ℝ, 0 < C ∧ ∀ y : Space3, 1 ≤ ‖y‖ → ‖U y - U0 y‖ ≤ C * ‖y‖ ^ (-(3 : ℝ))
  /-- Far-field decay `|Φ(y)| ≤ C |y|⁻⁴` for `|y| ≥ 1`, hence `Φ ∈ L²(ℝ³) ∩ L⁴(ℝ³)`. -/
  Phi_decay : ∃ C : ℝ, 0 < C ∧ ∀ y : Space3, 1 ≤ ‖y‖ → ‖Phi y‖ ≤ C * ‖y‖ ^ (-(4 : ℝ))
  /-- `U - U_0 ∈ L²(ℝ³)`, `Φ ∈ L²(ℝ³) ∩ L⁴(ℝ³)`, and `∇U, ∇Φ ∈ L²(ℝ³)`. -/
  diff_memLp2 : MemLp (fun y : Space3 => U y - U0 y) 2 (volume : Measure Space3)
  Phi_memLp2 : MemLp Phi 2 (volume : Measure Space3)
  Phi_memLp4 : MemLp Phi 4 (volume : Measure Space3)
  gradU_L2 : Integrable (fun y : Space3 => ∑ i : Fin 3, ‖partialDerivVec i U y‖ ^ 2)
  gradPhi_L2 : Integrable (fun y : Space3 => ∑ i : Fin 3, ‖partialDerivVec i Phi y‖ ^ 2)
  /-- Pointwise bound `|U(y)| ≤ C / (1 + |y|)` on `ℝ³`. -/
  U_pointwise_bound : ∃ C : ℝ, 0 < C ∧ ∀ y : Space3, ‖U y‖ ≤ C / (1 + ‖y‖)
  /-- Distributional divergence-free property of `U_0` across `0` (vanishing small-sphere flux `O(r)`). -/
  U0_weak_div_free : ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ → ∫ x : Space3, inner ℝ (U0 x) (gradScalar φ x) = 0
/-- Self-similar Navier--Stokes solution `u_*(t, x) = t⁻¹/² U(x / √t)` for `t > 0`. -/
noncomputable def uStar (c : CIJPProfileData) (t : ℝ) (x : Space3) : Space3 := (Real.sqrt t)⁻¹ • c.U ((Real.sqrt t)⁻¹ • x)
/-- Unstable linear mode `X_b(t, x) = b t^{λ - 1/2} Φ(x / √t)` for `t > 0`. -/
noncomputable def XMode (c : CIJPProfileData) (b t : ℝ) (x : Space3) : Space3 := (b * t ^ (c.lam - (1 / 2 : ℝ))) • c.Phi ((Real.sqrt t)⁻¹ • x)
/-- Cutoff solenoidal tail `W_θ(x) = ∇ × (θ(x) (U_0(x) × x))`. For the nonzero cited core `c.U0` (`U0_nonzero`) and a dilated cutoff `θ = θ_1.dilate ρ`
  (`ρ > 0`) equaling `1` on `‖x‖ ≥ ρ`, `W_θ(x) = c.U0(x)` for `‖x‖ > ρ` (`Section2Cutoff.lean` L444–445), so `W_θ` is not in `L²(ℝ³)`, while `∇W_θ ∈
  L²(ℝ³)`. -/
noncomputable def cutoffTail (U0 : Space3 → Space3) (θ : Space3 → ℝ) (x : Space3) : Space3 := curlVec (fun y => θ y • cross3 (U0 y) y) x
/-- Localized initial field `ψ_θ(x) = U_0(x) - W_θ(x)` (Section 2). -/
noncomputable def localizedField (U0 : Space3 → Space3) (θ : Space3 → ℝ) (x : Space3) : Space3 := U0 x - cutoffTail U0 θ x
/-- Approximate profile `V_b(t, x) = u_*(t, x) + X_b(t, x) - W_θ(x)` (Section 2). -/
noncomputable def approxProfile (c : CIJPProfileData) (θ : Space3 → ℝ) (b t : ℝ) (x : Space3) : Space3 :=
  uStar c t x + XMode c b t x - cutoffTail c.U0 θ x
/-- Exact Section 2 defect tensor: `D = ∇W + X_b ⊗ X_b - (u_* + X_b) ⊗ W - W ⊗ (u_* + X_b) + W ⊗ W`. -/
noncomputable def defectTensor (c : CIJPProfileData) (θ : Space3 → ℝ) (b t : ℝ) (x : Space3) (i k : Fin 3) : ℝ :=
  let W := cutoffTail c.U0 θ
  let uX := fun y => uStar c t y + XMode c b t y
  partialDerivScalar k (fun y => W y i) x + outerProd (XMode c b t x) (XMode c b t x) i k - outerProd (uX x) (W x) i k - outerProd (W x) (uX x) i k
    + outerProd (W x) (W x) i k
/-- Squared Frobenius norm `|B|² = ∑_{i, k} B_{ik}²` of a 3×3 tensor. -/
def tensorNormSq (B : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, ∑ k : Fin 3, (B i k) ^ 2
/-- Brouwer's no-retraction theorem (1911) on the closed unit ball of a nontrivial finite-dimensional real normed space (applied to `(F, |·|_*)` or
  `(Fin m → F, max_i |·|_*)` when nontrivial). -/
def BrouwerNoRetraction : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] (r : E → E),
    ContinuousOn r (Metric.closedBall (0 : E) 1) → (∀ x ∈ Metric.closedBall (0 : E) 1, ‖r x‖ = 1) → (∀ x ∈ Metric.sphere (0 : E) 1, r x = x) → False
/-! ## Concrete Smooth Cutoff and Spatial Mollifier Kernel -/
/-- Smooth cutoff function `θ_1 : ℝ³ → ℝ`, vanishing on `‖x‖ ≤ 1/2` and equaling `1` on `‖x‖ ≥ 1` (rotational invariance is neither asserted nor
  required; any smooth radial cutoff with these two plateau values satisfies these fields). -/
structure SmoothRadialCutoff where
  theta : Space3 → ℝ
  smooth : ContDiff ℝ ∞ theta
  zero_inner : ∀ x : Space3, ‖x‖ ≤ (1 / 2 : ℝ) → theta x = 0
  one_outer : ∀ x : Space3, 1 ≤ ‖x‖ → theta x = 1
/-- Dilated cutoff `θ_ρ(x) = θ_1(x / ρ)` for `ρ > 0`. -/
noncomputable def SmoothRadialCutoff.dilate (θ : SmoothRadialCutoff) (ρ : ℝ) (x : Space3) : ℝ := θ.theta (ρ⁻¹ • x)
/-- Smooth nonnegative spatial mollifier kernel `j ∈ C_c^∞(B_1)` with `∫ j = 1` (Section 4). -/
structure MollifierKernel where
  j : Space3 → ℝ
  smooth : ContDiff ℝ ∞ j
  nonneg : ∀ x : Space3, 0 ≤ j x
  supp_ball : tsupport j ⊆ Metric.ball (0 : Space3) 1
  integral_one : ∫ x : Space3, j x = 1
/-- Spatial mollification `(J_h w)(x) = ∫ h⁻³ j((x - y) / h) w(y) dy` for `h > 0`. -/
noncomputable def mollify (ker : MollifierKernel) (h : ℝ) (w : Space3 → Space3) (x : Space3) : Space3 :=
  ∫ y : Space3, (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • (x - y))) • w y
/-! ## Concrete Linearized Equation (4) and Compact-Test Projection `P` (Section 3) -/
/-- Forced linear heat-Stokes equation on `(σ, S) × ℝ³` tested against compact smooth solenoidal tests (pressure eliminated), with local `L²(B_R)` and
  weak solenoidality at every `s ∈ [σ, S]`. -/
def SatisfiesForcedHeatEq (σ S : ℝ) (G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (z : ℝ → Space3 → Space3) : Prop := (∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R →
    MemLp (z s) 2 (volume.restrict (Metric.ball (0 : Space3) R))) ∧
  (∀ s ∈ Set.Icc σ S, ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ → ∫ y : Space3, inner ℝ (z s y) (gradScalar φ y) = 0) ∧
  (∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Set.Ioo σ S ×ˢ (Set.univ : Set Space3) →
    (∀ s : ℝ, ∀ y : Space3, divVec (fun x => η (s, x)) y = 0) → ∫ s in Set.Ioo σ S, ∫ y : Space3,
      (-inner ℝ (z s y) (timeDerivVec η s y + laplacianVec (fun x => η (s, x)) y) - ∑ i : Fin 3, ∑ k : Fin 3,
            G s y i k * partialDerivScalar k (fun x => η (s, x) i) y) = 0)
/-- The linearized Navier--Stokes drift tensor `G = u_* ⊗ z + z ⊗ u_*`. -/
noncomputable def linearDriftTensor (c : CIJPProfileData) (z : ℝ → Space3 → Space3) (s : ℝ) (y : Space3) (i k : Fin 3) : ℝ :=
  outerProd (uStar c s y) (z s y) i k + outerProd (z s y) (uStar c s y) i k
/-- Linearized Navier--Stokes equation (4) at `u_*` tested on `(σ, S) × ℝ³` against solenoidal tests, with local `L²` and weak solenoidality at every `s ∈ [σ, S]`. -/
def SatisfiesLinearizedEq (c : CIJPProfileData) (σ S : ℝ) (z : ℝ → Space3 → Space3) : Prop := SatisfiesForcedHeatEq σ S (linearDriftTensor c z) z
/-- Weak pairing `⟨ℒ f, η⟩` of the similarity-variable linearized operator `ℒ f = Δ f + ½ y · ∇ f + ½ f - ℙ div(U ⊗ f + f ⊗ U)` with a smooth compactly
  supported solenoidal test `η` (integrated by parts onto `η`). -/
noncomputable def linearOpWeakPairing (c : CIJPProfileData) (f η : Space3 → Space3) : ℝ := ∫ y : Space3,
    (inner ℝ (f y) (laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - η y) + ∑ i : Fin 3, ∑ k : Fin 3,
          (outerProd (c.U y) (f y) i k + outerProd (f y) (c.U y) i k) * partialDerivScalar k (fun x => η x i) y)
/-- Finite-dimensional compact-test projection `P` onto `F` from smooth compact solenoidal dual tests (separate role from `Q`; both vanish when `F = {0}`). -/
structure CompactTestProjection (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (embed : F →ₗᵢ[ℝ] EnergySpace) where
  dim : ℕ
  basis : Fin dim → F
  tests : Fin dim → Space3 → Space3
  tests_solenoidal : ∀ k : Fin dim, IsSmoothCompactSolenoidal (tests k)
  dual_pairing : ∀ k l : Fin dim, ∫ y : Space3, inner ℝ ((embed (basis l)).1 y) (tests k y) = if k = l then 1 else 0
  span_eq_top : Submodule.span ℝ (Set.range basis) = ⊤
/-- Apply the compact-test projection `P` to any locally square-integrable vector field `u`. -/
noncomputable def CompactTestProjection.apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {embed : F →ₗᵢ[ℝ] EnergySpace}
    (proj : CompactTestProjection F embed) (u : Space3 → Space3) : F :=
  ∑ k : Fin proj.dim, (∫ y : Space3, inner ℝ (u y) (proj.tests k y)) • proj.basis k
/-- Spectral decomposition of the linearized semigroup `T(τ)` around `c.U` at exponent `a : ℝ` (the compared theorems supply `c.lam < a < 1/4` separately; allows `Subsingleton F`; `P` and `Q` play separate roles and both vanish when `F = {0}`). -/
structure SpectralSplitAt (c : CIJPProfileData) (a : ℝ) where
  /-- Strongly continuous linearized semigroup `T(τ)` on `H` for `τ ≥ 0`. -/
  T : ℝ → EnergySpace →L[ℝ] EnergySpace
  T_zero : T 0 = ContinuousLinearMap.id ℝ EnergySpace
  T_add : ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → T (τ₁ + τ₂) = (T τ₁).comp (T τ₂)
  /-- Strong continuity of `T(τ)` on `[0, ∞)` (in particular `T(τ) u → u` as `τ ↓ 0`). -/
  T_strong_cont : ∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0)
  /-- `T(τ)` solves the linearized Navier--Stokes equation (4) for `c.U` on `[1, S]`. -/
  T_solves_linearized : ∀ (u : EnergySpace) (S : ℝ), 1 < S → SatisfiesLinearizedEq c 1 S
      (fun s x => (Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • x))
  /-- Real finite-dimensional spectral subspace `F` for `|ζ| > e^a` (may be trivial, `Subsingleton F`). -/
  F : Type
  F_normed : NormedAddCommGroup F
  F_inner : InnerProductSpace ℝ F
  F_finiteDim : FiniteDimensional ℝ F
  /-- Isometric inclusion of `F` into `H = L²_σ(ℝ³)`. -/
  embed : F →ₗᵢ[ℝ] EnergySpace
  /-- Riesz spectral projection `Q : H →L[ℝ] F` onto `F` commuting with `T` (separate role from compact-test `P`). -/
  Q : EnergySpace →L[ℝ] F
  Q_idem_on_F : ∀ f : F, Q (embed f) = f
  Q_comm_T : ∀ τ : ℝ, 0 ≤ τ → ∀ u : EnergySpace, T τ (embed (Q u)) = embed (Q (T τ u))
  /-- Slow-mode decay on `(I - Q) H` (Eq. (5)): `‖T(n)(u - embed (Q u))‖ ≤ C_slow e^{(a - δ_0) n} ‖u‖`. -/
  C_slow : ℝ
  C_slow_pos : 0 < C_slow
  delta0 : ℝ
  delta0_pos : 0 < delta0
  slow_decay : ∀ (n : ℕ) (u : EnergySpace), ‖T (n : ℝ) (u - embed (Q u))‖ ≤ C_slow * Real.exp ((a - delta0) * (n : ℝ)) * ‖u‖
  /-- Finite-dimensional generator matrix `L : F →L[ℝ] F` (`T(τ)|_F = e^{τ L}` for `τ ≥ 0`). -/
  L : F →L[ℝ] F
  T_on_F : ∀ (τ : ℝ), 0 ≤ τ → ∀ (f : F), T τ (embed f) = embed (NormedSpace.exp (τ • L) f)
  /-- `L` agrees with the actual linearized operator `ℒ` on smooth compact solenoidal tests. -/
  L_eq_scriptL : ∀ (f : F) (η : Space3 → Space3), IsSmoothCompactSolenoidal η → ∫ y : Space3, inner ℝ ((embed (L f)).1 y) (η y) =
      linearOpWeakPairing c (embed f).1 η
  /-- Spectral gap `Re spec(L) > a`: exponential decay of `e^{-r (L - a I)}` on `F`. -/
  C_exp : ℝ
  C_exp_pos : 0 < C_exp
  gamma_exp : ℝ
  gamma_exp_pos : 0 < gamma_exp
  exp_decay : ∀ (r : ℝ), 0 ≤ r → ∀ f : F, ‖NormedSpace.exp ((-r) • (L - a • ContinuousLinearMap.id ℝ F)) f‖ ≤ C_exp * Real.exp (-gamma_exp * r) * ‖f‖
  /-- Explicit compact-test projection `P` onto `F` (separate role from Riesz `Q`; both vanish when `F = {0}`). -/
  proj : CompactTestProjection F embed
  /-- Genuine `F ⊆ H¹` regularity: every `f ∈ F` has a weak spatial gradient in `L²(ℝ³)` with squared `L²` norm bounded by `C_H1 ‖f‖²`. -/
  C_H1 : ℝ
  C_H1_pos : 0 < C_H1
  F_in_H1 : ∀ f : F, ∃ gradF : Space3 → Fin 3 → Space3, (∀ i : Fin 3, MemLp (fun x : Space3 => gradF x i) 2 (volume : Measure Space3)) ∧
    (∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η → ∫ x : Space3, inner ℝ (gradF x i) (η x) =
        -(∫ x : Space3, inner ℝ ((embed f).1 x) (partialDerivVec i η x))) ∧
    (∫ x : Space3, ∑ i : Fin 3, ‖gradF x i‖ ^ 2) ≤ C_H1 * ‖f‖ ^ 2
attribute [instance] SpectralSplitAt.F_normed SpectralSplitAt.F_inner SpectralSplitAt.F_finiteDim
/-- The embedded spectral subspace `embed(F) ⊆ H`. -/
def SpectralSplitAt.subspace {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a) : Set EnergySpace := Set.range sp.embed
/-- The compact-test projection `P` of `sp`. -/
noncomputable def SpectralSplitAt.P {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a) : (Space3 → Space3) → sp.F := sp.proj.apply
/-- The shifted generator `A = L - a I` on the finite-dimensional fast subspace `F`. -/
noncomputable def SpectralSplitAt.A {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a) : sp.F →L[ℝ] sp.F :=
  sp.L - a • ContinuousLinearMap.id ℝ sp.F
/-- The squared expanding Lyapunov norm `|f|_*² = ∫_0^∞ ‖e^{-r A} f‖₂² dr` (Section 3). -/
noncomputable def SpectralSplitAt.lyapNormSq {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a) (f : sp.F) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), ‖NormedSpace.exp ((-r) • sp.A) f‖ ^ 2
/-- The expanding Lyapunov norm `|f|_* = √(∫_0^∞ ‖e^{-r A} f‖₂² dr)` on `F` (Section 3). -/
noncomputable def SpectralSplitAt.lyapNorm {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a) (f : sp.F) : ℝ := Real.sqrt (sp.lyapNormSq f)
/-- The expanding Lyapunov inner product `(f, g)_* = ∫_0^∞ ⟨e^{-r A} f, e^{-r A} g⟩₂ dr` on `F`. -/
noncomputable def SpectralSplitAt.lyapInner {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a) (f g : sp.F) : ℝ := ∫ r in Set.Ioi (0 : ℝ),
    inner ℝ (NormedSpace.exp ((-r) • sp.A) f) (NormedSpace.exp ((-r) • sp.A) g)
/-! ## Concrete Regularized Navier--Stokes Equation (8) and Centered Energy (10) -/
/-- A finite collection of `m` separated centers `x_1, ..., x_m` with pairwise disjoint closed cutoff balls `closedBall (x_i) (ρ_i)`. -/
structure SeparatedCenters (m : ℕ) where
  centers : Fin m → Space3
  radii : Fin m → ℝ
  radii_pos : ∀ i : Fin m, 0 < radii i
  disjoint_balls : ∀ i j : Fin m, i ≠ j → Disjoint (Metric.closedBall (centers i) (radii i)) (Metric.closedBall (centers j) (radii j))
/-- Sum of `m` translated approximate profiles `V_b(t, x) = ∑_i V_{b_i}(t, x - x_i)`. -/
noncomputable def multiApproxProfile (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (b : Fin m → Set.Icc (-1 : ℝ) 1) (t : ℝ) (x : Space3) : Space3 :=
  ∑ i : Fin m, approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i)
/-- Sum of `m` translated defect tensors plus the cross-interaction tensor `∑_{i ≠ j} V_i ⊗ V_j` (Section 2 and Section 7). -/
noncomputable def multiDefectTensor (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (b : Fin m → Set.Icc (-1 : ℝ) 1) (t : ℝ) (x : Space3) (p q : Fin 3) : ℝ :=
  (∑ i : Fin m, defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p q) +
  (∑ i : Fin m, ∑ j : Fin m, if i = j then 0 else outerProd (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
      (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q)
/-- Regularized Navier--Stokes equation (8) on `(ε, 1) × ℝ³` (interior tests) with `w ε = w0`, mollifier `J_h`, drift `V`, forcing `D`. -/
structure IsRegularizedSolution (ker : MollifierKernel) (V : ℝ → Space3 → Space3) (D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (w0 : EnergySpace) (ε h : ℝ)
    (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ) : Prop where
  continuous_H : ContinuousOn w (Set.Icc ε 1)
  init_eq : w ε = w0
  grad_memLp2 : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradW tx.1 tx.2 i) 2 ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3))
  weak_grad : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε 1)), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
      ∫ x : Space3, inner ℝ (gradW t x i) (η x) = -(∫ x : Space3, inner ℝ ((w t).1 x) (partialDerivVec i η x))
  pressure_memLp2 : MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2 ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3))
  distributional_eq : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Set.Ioo ε 1 ×ˢ (Set.univ : Set Space3) →
      ∫ t in Set.Ioo ε 1, ∫ x : Space3, (-inner ℝ ((w t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x) - ∑ i : Fin 3, ∑ k : Fin 3,
              (outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k + outerProd ((w t).1 x) (V t x) i k + outerProd (V t x) ((w t).1 x) i k
                + D t x i k) * partialDerivScalar k (fun y => η (t, y) i) x
          - p t x * divVec (fun y => η (t, y)) x) = 0
  energy_identity : ∀ t : ℝ, t ∈ Set.Icc ε 1 → (1 / 2 : ℝ) * ‖w t‖ ^ 2 + ∫ q in Set.Ioo ε t, ∫ x : Space3, gradNormSq gradW q x =
      (1 / 2 : ℝ) * ‖w0‖ ^ 2 + ∫ q in Set.Ioo ε t, ∫ x : Space3, ∑ i : Fin 3, ∑ k : Fin 3, (outerProd ((w q).1 x) (V q x) i k
              + outerProd (V q x) ((w q).1 x) i k + D q x i k) * (gradW q x k) i
/-- Concrete centered energy functional `E_r(t)` (Eq. (10)) around `center` on `[ε, t]`: `E_r(t) = r^{-2d} (sup_{ε ≤ q ≤ t} ∫_{B_r(center)} |w(q)|² +
  ∫_ε^t ∫_{B_r(center)} |∇w|²)`. -/
noncomputable def centeredEnergy (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3) (center : Space3) (a ε r t : ℝ) : ℝ :=
  r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) * (sSup { val : ℝ | ∃ q ∈ Set.Icc ε t, val = ∫ y in Metric.ball center r, ‖(w q).1 y‖ ^ 2 } +
     ∫ q in Set.Ioo ε t, ∫ y in Metric.ball center r, gradNormSq gradW q y)
/-- Running supremum `sup_{r ≥ √t} E_r(t)` around `center`. -/
noncomputable def supCenteredEnergy (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3) (center : Space3) (a ε t : ℝ) : ℝ :=
  sSup { val : ℝ | ∃ r : ℝ, Real.sqrt t ≤ r ∧ val = centeredEnergy w gradW center a ε r t }
/-- Concrete rescaled test coordinate `P Y_i(t) = P [ t^{1/2 - a} w(t, center + √t ·) ] ∈ F`. -/
noncomputable def rescaledProjCoord {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a) (w : ℝ → EnergySpace) (center : Space3) (t : ℝ) : sp.F :=
  sp.P (fun y : Space3 => t ^ ((1 : ℝ) / 2 - a) • (w t).1 (center + Real.sqrt t • y))
/-- Concrete local `L²` growth bound (Eq. (6)) for a local weak solution `z` of Eq. (4). -/
def HasLinearGrowthBound (a σ S C_grow : ℝ) (z : ℝ → Space3 → Space3) : Prop := ∀ s : ℝ, σ ≤ s → s ≤ S → ∀ R : ℝ, Real.sqrt s ≤ R → 0 < R →
    ∫ y in Metric.ball (0 : Space3) R, ‖z s y‖ ^ 2 ≤ (C_grow * R ^ ((1 : ℝ) / 2 + 2 * a)) ^ 2
/-- Concrete weak initial trace of `z` at `s = σ` against compact smooth solenoidal tests: `0` if `σ = 0`, and `σ^{a - 1/2} f(· / √σ)` if `σ > 0` with
  `initF = some f`. -/
def HasLinearInitialTrace {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a) (σ S : ℝ) (z : ℝ → Space3 → Space3) (initF : Option sp.F) : Prop :=
  (σ = 0 ↔ initF = none) ∧
  (∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η → ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ (z s y) (η y)) (Set.Icc σ S) ∧
    (σ = 0 → ∫ y : Space3, inner ℝ (z 0 y) (η y) = 0) ∧ (∀ f : sp.F, initF = some f → 0 < σ → ∫ y : Space3, inner ℝ (z σ y) (η y) = ∫ y : Space3,
          inner ℝ (σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f).1 ((Real.sqrt σ)⁻¹ • y)) (η y)))
/-! ## General Textbook Functional Analysis & 3D PDE Theorems -/
/-- General textbook analytic Fredholm / Riesz spectral theory (Kato 1966; Reed--Simon I) and forced 3D heat / Liouville theory (Ladyzhenskaya 1969; Evans). -/
structure GeneralHeatAndFredholmInputs where
  /-- Analytic Fredholm & Riesz spectral decomposition: countable exceptional set `specRadii` such that every `a > -1/4` with `exp a ∉ specRadii` gives a split (Kato; Reed--Simon). -/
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
  /-- Abstract Volterra semigroup decomposition `(T_0, K)` for smooth decaying `U` obeying decay, compactness, compatibility, and physical-time linearized equation laws (intended realization: 3D free similarity heat semigroup and projected drift kernel; Ladyzhenskaya; Stein). -/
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
  /-- Banach-space Volterra integral semigroup `T(τ)` with compact `T(1) - T_0(1)` (Pazy; Hille--Phillips). -/
  volterra_compact_semigroup : ∀ (T0 K : ℝ → EnergySpace →L[ℝ] EnergySpace) (C_K : ℝ), 0 < C_K → T0 0 = ContinuousLinearMap.id ℝ EnergySpace →
      (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → T0 (τ₁ + τ₂) = (T0 τ₁).comp (T0 τ₂)) → (∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T0 τ u) (Set.Ici 0)) →
      (∀ τ : ℝ, 0 ≤ τ → ‖T0 τ‖ ≤ Real.exp (-τ / 4)) → (∀ h : ℝ, 0 < h → IsCompactOperator (K h)) → ContinuousOn K (Set.Ioi 0) →
      (∀ s t : ℝ, 0 ≤ s → 0 < t → K (s + t) = (T0 s).comp (K t)) →
      (∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * Real.exp (-h / 4) * (Real.exp h - 1) ^ (-(1 : ℝ) / 2)) → ∃ T : ℝ → EnergySpace →L[ℝ] EnergySpace,
        T 0 = ContinuousLinearMap.id ℝ EnergySpace ∧ (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → T (τ₁ + τ₂) = (T τ₁).comp (T τ₂)) ∧
        (∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0)) ∧ (∀ τ : ℝ, 0 ≤ τ → ∀ u : EnergySpace,
          T τ u = T0 τ u - ∫ r in Set.Ioo (0 : ℝ) τ, K (τ - r) (T r u)) ∧
        IsCompactOperator (T 1 - T0 1)
  /-- Weak-to-mild semigroup representation `X(s) = T(log(s/r)) X(r)` for `0 < r ≤ s` with `σ ≤ r, s ≤ S` (Ladyzhenskaya; Pazy). -/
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
  /-- `C([σ, S]; H)` recovery, weak `L²` spatial gradient, and heat energy bound (justified by Duhamel, backward testing, and harmonic Liouville; Evans; Ladyzhenskaya). -/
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
  /-- Orthogonal-test separation in `H` by smooth compactly supported solenoidal fields (consequence of density; Temam; Galdi). -/
  solenoidal_tests_separate : ∀ u : EnergySpace, (∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η → ∫ y : Space3, inner ℝ (u.1 y) (η y) = 0) → u = 0
  /-- Joint a.e. strongly measurable space-time representative agreeing a.e. on every slice `s ∈ [σ, S]` (Weyl/Liouville + Pettis; Evans). -/
  weyl_liouville_joint_measurable : ∀ (σ S d C_poly : ℝ) (z : ℝ → Space3 → Space3), 0 ≤ σ → σ < S → 0 < d → d < 1 → 0 ≤ C_poly →
      (∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R → MemLp (z s) 2 (volume.restrict (Metric.ball (0 : Space3) R))) →
      (∀ s ∈ Set.Icc σ S, ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ → ∫ y : Space3, inner ℝ (z s y) (gradScalar φ y) = 0) →
      (∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R → ∫ y in Metric.ball (0 : Space3) R, ‖z s y‖ ^ 2 ≤ (C_poly * (1 + R ^ d)) ^ 2) →
      (∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η → ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ (z s y) (η y)) (Set.Icc σ S)) →
      ∃ z_meas : ℝ → Space3 → Space3, AEStronglyMeasurable (fun tx : ℝ × Space3 => z_meas tx.1 tx.2)
          ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)) ∧
        ∀ s ∈ Set.Icc σ S, z_meas s =ᵐ[volume] z s
/-- General textbook spatially mollified 3D NS well-posedness (Leray 1934 framework; Ladyzhenskaya 1969), Calderon--Zygmund pressure (Stein), Gagliardo--Nirenberg, CKN (1982) local energy, and Aubin--Lions / Leray--Hopf compactness. -/
structure GeneralMollifiedNSInputs where
  /-- Existence on `[ε, 1]` for spatially mollified 3D NS (8) with fixed bounded drift `V` and `L²` forcing `D` (Leray 1934 framework; Ladyzhenskaya). -/
  mollified_NS_wellposed : ∀ (ker : MollifierKernel) (V : ℝ → Space3 → Space3) (D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ)
      (ε h : ℝ), 0 < ε → ε < 1 → 0 < h → h ≤ Real.sqrt ε → AEStronglyMeasurable (fun tx : ℝ × Space3 => V tx.1 tx.2)
        ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)) →
      (∃ C_V : ℝ, ∀ t ∈ Set.Icc ε 1, ∀ x : Space3, ‖V t x‖ ≤ C_V) → (∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => D tx.1 tx.2 i k) 2
        ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3))) →
      ∀ w0 : EnergySpace, ∃ (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
          IsRegularizedSolution ker V D w0 ε h w gradW p
  /-- Global continuation on `[T_0, ∞)` for pure spatially mollified 3D NS (`V = 0, D = 0`) (Leray 1934 framework). -/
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
  /-- Compactness on `(0, ∞) × ℝ³` yielding positive-time distributional NS and local energy inequality before initial trace/extension (CKN 1982 / Leray framework). -/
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
  /-- Extension of global and local energy inequalities down to `t = 0` from strong attainment (CKN 1982 / Leray framework). -/
  energy_extension_to_zero : ∀ (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ) (u_in : EnergySpace),
      (∀ φ : EnergySpace, ContinuousOn (fun t : ℝ => inner ℝ (u t) φ) (Set.Ioi 0)) → Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds u_in) →
      (∀ T : ℝ, 0 < T → ∃ M_T : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, ‖u t‖ ≤ M_T) → (∀ T : ℝ, 0 < T → ∀ i : Fin 3,
        MemLp (fun tx : ℝ × Space3 => gradU tx.1 tx.2 i) 2 (SpaceTimeMeasure T)) →
      IsWeakSpatialGrad u gradU → (∀ T : ℝ, 0 < T → MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) ((5 : ℝ≥0∞) / 3) (SpaceTimeMeasure T)) →
      SatisfiesDistributionalNS u p → SatisfiesLocalEnergyInequalityPos u gradU p → SatisfiesGlobalEnergyInequality u gradU u_in ∧
      SatisfiesLocalEnergyInequality u gradU p u_in
  /-- Velocity and a.e.-gradient uniqueness and continuous dependence on `w0 ∈ H` on `[ε, 1]` for fixed `(V, D)` (Leray 1934 framework; Ladyzhenskaya). -/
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
  /-- Abstract pressure map on raw tensors obeying `L²`/`L^{5/3}`/far-field/weak-`L²` bounds and weak-solution identification (intended realization: double Riesz `ℛ(F)`; Stein; CKN). -/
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
  /-- Localized energy identity for linear parabolic weak solutions with bounded weakly solenoidal drift `B`, `L²` forcing `F`, and `L²` pressure `p` (Ladyzhenskaya; Lions; CKN). -/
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
  /-- 3D Gagliardo--Nirenberg--Sobolev interpolation `L^∞_t L²_x ∩ L²_t H¹_x ↪ L^{10/3}_{t,x}` (Ladyzhenskaya; Nirenberg; CKN). -/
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
  /-- Local Aubin--Lions / Rellich--Kondrachov compactness on varying intervals `[σ_j, S_j] ⊆ [0, 1]` (Aubin; Lions; Simon). -/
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
/-! ## Section 2: Localized Singular Field and Uniform Defect Bound -/
/-- Section 2 curl identity: `∇ × (U_0 × x) = U_0` off `0` for smooth off-zero divergence-free degree `-1` `U_0`. -/
theorem sec2_curl_cross_eq_self (U0 : Space3 → Space3) (hSmooth : ContDiffOn ℝ ∞ U0 ({(0 : Space3)}ᶜ)) (hDiv : ∀ x : Space3, x ≠ 0 → divVec U0 x = 0)
    (hHom : ∀ t : ℝ, 0 < t → ∀ x : Space3, x ≠ 0 → U0 (t • x) = t⁻¹ • U0 x) : ∀ x : Space3, x ≠ 0 → curlVec (fun y => cross3 (U0 y) y) x = U0 x := by
  sorry
/-- Section 2 cutoff localization `ψ ∈ H` (`‖ψ‖ < η`, support in `B_η(0)`, core `c.U0`, smooth cutoff with two plateaus), `V_b(t) → ψ`, and uniform `L²` defect bound for `|b| ≤ 1`, `0 < t ≤ 1`. -/
theorem sec2_localized_field_and_defect (c : CIJPProfileData) : ∀ η : ℝ, 0 < η → ∃ (θ : SmoothRadialCutoff) (ρ : ℝ) (ψ : EnergySpace), 0 < ρ ∧
        SmoothOffOriginCoreSupportedIn ψ c.U0 η ∧ ((ψ.1 : Space3 → Space3) =ᵐ[volume] localizedField c.U0 (θ.dilate ρ)) ∧ ‖ψ‖ < η ∧ (∀ b : ℝ, |b| ≤ 1 →
          (∀ t : ℝ, 0 < t → MemLp (fun x : Space3 => approxProfile c (θ.dilate ρ) b t x - (ψ.1 : Space3 → Space3) x) 2 (volume : Measure Space3)) ∧
          Filter.Tendsto (fun t : ℝ => ∫ x : Space3, ‖approxProfile c (θ.dilate ρ) b t x - (ψ.1 : Space3 → Space3) x‖ ^ 2)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
        (∃ C_D : ℝ, 0 < C_D ∧ ∀ b : ℝ, |b| ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 → (∀ i k : Fin 3,
              MemLp (fun x : Space3 => defectTensor c (θ.dilate ρ) b t x i k) 2 (volume : Measure Space3)) ∧
            ∫ x : Space3, tensorNormSq (defectTensor c (θ.dilate ρ) b t x) ≤ C_D) := by
  sorry
/-! ## Section 3: Spectral Split Application, Expanding Norm, and Lemma 3.1 -/
/-- Section 3.1 spectral split at `a ∈ (λ, 1/4)` with Lyapunov norm equivalence, `2(f, A f)_* = ‖f‖₂²`, nonincrease under `e^{-τ A}` (`τ ≥ 0`), and dyadic sum. -/
theorem sec3_spectral_split_and_lyapunov (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs) :
    ∃ (a : ℝ) (_ha1 : c.lam < a) (_ha2 : a < (1 : ℝ) / 4) (sp : SpectralSplitAt c a),
      let d := (1 : ℝ) / 2 + 2 * a
      (0 < d ∧ d < 1 ∧ 0 < 1 - 4 * a ∧ (1 : ℝ) / 2 < (3 : ℝ) / 2 - d) ∧ (∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧
        ∀ f : sp.F, c1 * ‖f‖ ≤ sp.lyapNorm f ∧ sp.lyapNorm f ≤ c2 * ‖f‖) ∧
      (∀ f : sp.F, 2 * sp.lyapInner f (sp.A f) = ‖f‖ ^ 2) ∧ (∀ τ : ℝ, 0 ≤ τ → ∀ f : sp.F,
        sp.lyapNorm (NormedSpace.exp ((-τ) • sp.A) f) ≤ sp.lyapNorm f) ∧
      (∀ s : ℝ, 0 < s → ∑' k : ℕ, ((2 : ℝ) ^ k * Real.sqrt s) ^ (2 * d - 2) = s ^ (d - 1) / (1 - (2 : ℝ) ^ (4 * a - 1))) := by
  sorry
/-- Lemma 3.1: from local Eq. (4), Eq. (6) growth, and `HasLinearInitialTrace`, recovers `zH, ZH` on `[σ, S]` with `Z(s) ∈ F`, `P Z(s) = Z(s)`, `s ∂_s P Z(s) = A(P Z(s))` for `s > 0`, and `C_grow`-independent Eq. (7) bounds. -/
theorem lemma_3_1 (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs)
    (a : ℝ) (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4) (sp : SpectralSplitAt c a) : ∃ C_F : ℝ, 0 < C_F ∧
      ∀ (σ S C_grow : ℝ), 0 ≤ σ → σ < S → S ≤ 1 → 0 ≤ C_grow → ∀ (z : ℝ → Space3 → Space3) (initF : Option sp.F), SatisfiesLinearizedEq c σ S z →
          HasLinearGrowthBound a σ S C_grow z → HasLinearInitialTrace sp σ S z initF →
          ∃ (zH ZH : ℝ → EnergySpace) (gradZ : ℝ → Space3 → Fin 3 → Space3), (∀ s ∈ Set.Icc σ S, ((zH s).1 : Space3 → Space3) =ᵐ[volume] z s) ∧
            (σ = 0 → zH 0 = 0) ∧ (∀ f : sp.F, initF = some f → 0 < σ → ((zH σ).1 : Space3 → Space3) =ᵐ[volume]
                fun y => σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f).1 ((Real.sqrt σ)⁻¹ • y)) ∧
            (∀ s ∈ Set.Icc σ S, 0 < s → ((ZH s).1 : Space3 → Space3) =ᵐ[volume] fun y => s ^ ((1 : ℝ) / 2 - a) • z s (Real.sqrt s • y)) ∧
            (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradZ tx.1 tx.2 i) 2 ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3))) ∧
            (∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
                ∫ y : Space3, inner ℝ (gradZ s y i) (η y) = -(∫ y : Space3, inner ℝ ((zH s).1 y) (partialDerivVec i η y))) ∧
            (∀ s ∈ Set.Icc σ S, 0 < s → ZH s ∈ sp.subspace) ∧ (∀ s ∈ Set.Icc σ S, 0 < s → sp.embed (sp.P (ZH s).1) = ZH s) ∧ (∀ s ∈ Set.Icc σ S, 0 < s →
              HasDerivWithinAt (fun q : ℝ => sp.P (ZH q).1) (s⁻¹ • sp.A (sp.P (ZH s).1)) (Set.Icc σ S) s) ∧
            (∀ s ∈ Set.Icc σ S, ‖zH s‖ ^ 2 ≤ C_F * S ^ ((1 : ℝ) / 2 + 2 * a) * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2) ∧
            (∫ s in Set.Ioo σ S, ∫ y : Space3, gradNormSq gradZ s y ≤ C_F * S ^ ((1 : ℝ) / 2 + 2 * a) * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2) := by
  sorry
/-! ## Section 4: Compactness at the Initial Time (Lemma 4.1) -/
/-- Lemma 4.1: (a) under both bootstrap bounds on `[ε, t]`, strict energy `< M²` for large `M`, small `t`; (b) under both bounds at fixed `M` along `t_j → 0`, subsequence `P Y_j(t_j) → v`, `t_j d_j → A v` at a chosen center. -/
theorem lemma_4_1 (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs) (ns : GeneralMollifiedNSInputs)
    (a : ℝ) (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4) (sp : SpectralSplitAt c a) (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (g : EnergySpace) (hg : ∀ i : Fin m, CenteredBound g (cfg.centers i)) : (∃ M_min : ℝ, 0 < M_min ∧
      ∀ M : ℝ, M_min ≤ M → ∃ T_str : ℝ, 0 < T_str ∧ T_str < 1 ∧ ∀ (b : Fin m → Set.Icc (-1 : ℝ) 1) (ε h t : ℝ) (f : Fin m → sp.F)
            (w0 : EnergySpace) (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
            0 < ε → ε ≤ t → t ≤ T_str → 0 < h → h ≤ Real.sqrt ε → (∀ k : Fin m, sp.lyapNorm (f k) ≤ 2) → ((w0.1 : Space3 → Space3) =ᵐ[volume] fun x =>
              mollify ker ε g.1 x + ∑ k : Fin m, ε ^ (a - (1 / 2 : ℝ)) • (sp.embed (f k)).1 ((Real.sqrt ε)⁻¹ • (x - cfg.centers k))) →
            IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b) w0 ε h w gradW p → (∀ k : Fin m, ∀ q ∈ Set.Icc ε t,
              supCenteredEnergy w gradW (cfg.centers k) a ε q ≤ M ^ 2 ∧ sp.lyapNorm (rescaledProjCoord sp w (cfg.centers k) q) ≤ 1) →
            ∀ k : Fin m, supCenteredEnergy w gradW (cfg.centers k) a ε t < M ^ 2) ∧
    (∀ (M : ℝ), 0 < M → ∀ (b : ℕ → Fin m → Set.Icc (-1 : ℝ) 1) (ε h t : ℕ → ℝ) (f : ℕ → Fin m → sp.F) (w0 : ℕ → EnergySpace) (w : ℕ → ℝ → EnergySpace)
        (gradW : ℕ → ℝ → Space3 → Fin 3 → Space3) (p : ℕ → ℝ → Space3 → ℝ) (i : Fin m),
        (∀ j, 0 < ε j ∧ ε j ≤ t j ∧ t j ≤ 1 ∧ 0 < h j ∧ h j ≤ Real.sqrt (ε j)) → Filter.Tendsto t Filter.atTop (nhds 0) →
        (∀ j, ∀ k : Fin m, sp.lyapNorm (f j k) ≤ 2) → (∀ j, ((w0 j).1 : Space3 → Space3) =ᵐ[volume] fun x =>
          mollify ker (ε j) g.1 x + ∑ k : Fin m, (ε j) ^ (a - (1 / 2 : ℝ)) • (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k))) →
        (∀ j, IsRegularizedSolution ker (multiApproxProfile c θ cfg (b j)) (multiDefectTensor c θ cfg (b j)) (w0 j) (ε j) (h j) (w j) (gradW j) (p j)) →
        (∀ j, ∀ k : Fin m, ∀ q ∈ Set.Icc (ε j) (t j), supCenteredEnergy (w j) (gradW j) (cfg.centers k) a (ε j) q ≤ M ^ 2 ∧
          sp.lyapNorm (rescaledProjCoord sp (w j) (cfg.centers k) q) ≤ 1) →
        ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ (v : sp.F) (d_seq : ℕ → sp.F), (∀ j : ℕ, HasDerivWithinAt
              (fun q => rescaledProjCoord sp (w (φ j)) (cfg.centers i) q) (d_seq j) (Set.Icc (ε (φ j)) 1) (t (φ j))) ∧
            Filter.Tendsto (fun j => rescaledProjCoord sp (w (φ j)) (cfg.centers i) (t (φ j))) Filter.atTop (nhds v) ∧ Filter.Tendsto
              (fun j => t (φ j) • d_seq j) Filter.atTop (nhds (sp.A v))) := by
  sorry
/-! ## Section 5: Choosing the Initial Correction (Proposition 5.1) -/
/-- Proposition 5.1: uniform `M, T` before `(b, ε, h)` and shooting choice `|f_k|_* ≤ 2` preserving both bootstrap bounds on `[ε, T]`. -/
theorem proposition_5_1 (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs) (ns : GeneralMollifiedNSInputs) (brouwer : BrouwerNoRetraction)
    (a : ℝ) (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4) (sp : SpectralSplitAt c a) (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (g : EnergySpace) (hg : ∀ i : Fin m, CenteredBound g (cfg.centers i)) : ∃ (M T : ℝ), 0 < M ∧ 0 < T ∧ T < 1 ∧
      ∀ (b : Fin m → Set.Icc (-1 : ℝ) 1) (ε h : ℝ), 0 < ε → ε < T → 0 < h → h ≤ Real.sqrt ε →
        ∃ (f : Fin m → sp.F) (w0 : EnergySpace) (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
          (∀ k : Fin m, sp.lyapNorm (f k) ≤ 2) ∧ ((w0.1 : Space3 → Space3) =ᵐ[volume] fun x =>
            mollify ker ε g.1 x + ∑ k : Fin m, ε ^ (a - (1 / 2 : ℝ)) • (sp.embed (f k)).1 ((Real.sqrt ε)⁻¹ • (x - cfg.centers k))) ∧
          IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b) w0 ε h w gradW p ∧ (∀ k : Fin m, ∀ t ∈ Set.Icc ε T,
            supCenteredEnergy w gradW (cfg.centers k) a ε t ≤ M ^ 2 ∧ sp.lyapNorm (rescaledProjCoord sp w (cfg.centers k) t) ≤ 1) := by
  sorry
/-! ## Section 6: Switched Limit, Strong Attainment, Lebesgue Differentiation, and Theorem 1.1 -/
/-- Section 6 strong attainment: for `d > 0` and `T0 > 0`, weak convergence `u(q) - V(q) ⇀ g`, sharp norm bound on `(0, T0]`, and `V(q) → ψ` imply `u(q) → g + ψ` strongly in `H`. -/
theorem sec6_strong_initial_trace (u V : ℝ → EnergySpace) (g ψ : EnergySpace) (C M d T0 : ℝ) (hd : 0 < d) (hT0 : 0 < T0) (hWeak : ∀ φ : EnergySpace,
      Filter.Tendsto (fun q : ℝ => inner ℝ (u q - V q) φ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (inner ℝ g φ)))
    (hSharp : ∀ q : ℝ, 0 < q → q ≤ T0 → ‖u q - V q‖ ^ 2 ≤ ‖g‖ ^ 2 + C * (M ^ 2 * q ^ d + q))
    (hV : Filter.Tendsto V (nhdsWithin 0 (Set.Ioi 0)) (nhds ψ)) : Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds (g + ψ)) := by
  sorry
/-- Section 6 Lebesgue differentiation: every `g ∈ H` obeys the centered bound (2) at Lebesgue-almost every `x ∈ ℝ³`. -/
theorem sec6_ae_centered_bound (g : EnergySpace) : ∀ᵐ x : Space3, CenteredBound g x := by
  sorry
/-- Section 6 & 7 switched-limit theorem: for qualifying centers and matched `ψ_i`, global suitable Leray--Hopf solutions from `g + ∑ ψ_i` with uniform centered remainder bound for `R ≥ 1`, `0 < t ≤ T0`. -/
theorem sec6_switched_limit_to_suitable_LH (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs)
    (ns : GeneralMollifiedNSInputs) (brouwer : BrouwerNoRetraction) (a : ℝ) (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4) (sp : SpectralSplitAt c a)
    (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m) (psiAt : Fin m → EnergySpace)
    (hpsi : ∀ i : Fin m, ((psiAt i).1 : Space3 → Space3) =ᵐ[volume] fun x => localizedField c.U0 (θ.dilate (cfg.radii i)) (x - cfg.centers i))
    (g : EnergySpace) (hg : ∀ i : Fin m, CenteredBound g (cfg.centers i)) : ∃ (M T0 : ℝ), 0 < M ∧ 0 < T0 ∧ T0 < 1 ∧ ∀ b : Fin m → Set.Icc (-1 : ℝ) 1,
        ∃ (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
          IsGlobalSuitableLerayHopfSolution u gradU p (g + ∑ i : Fin m, psiAt i) ∧ (∀ i : Fin m, ∀ R : ℝ, 1 ≤ R → ∀ t : ℝ, 0 < t → t ≤ T0 →
            ∫ y in Metric.ball (cfg.centers i) (R * Real.sqrt t), ‖(u t).1 y - multiApproxProfile c θ cfg b t y‖ ^ 2 ≤
                (M * R ^ ((1 : ℝ) / 2 + 2 * a) * t ^ (a + (1 : ℝ) / 4)) ^ 2) := by
  sorry
/-- Theorem 1.1(a): single small localized `ψ ∈ H` with core `c.U0` giving continuum immediate branching for `g + τ_x ψ` at every qualifying `(g, x)`. -/
theorem theorem_1_1a (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs) (ns : GeneralMollifiedNSInputs) (brouwer : BrouwerNoRetraction) :
    ∀ η : ℝ, 0 < η → ∃ ψ : EnergySpace, SmoothOffOriginCoreSupportedIn ψ c.U0 η ∧ ‖ψ‖ < η ∧ ∀ (g : EnergySpace) (x : Space3),
          CenteredBound g x → HasContinuumSolutions (g + tauH x ψ) := by
  sorry
/-- Theorem 1.1(b): same fixed `ψ ∈ H` gives continuum immediate branching for `g + τ_x ψ` at Lebesgue-a.e. `x ∈ ℝ³` for every `g ∈ H`. -/
theorem theorem_1_1b (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs) (ns : GeneralMollifiedNSInputs) (brouwer : BrouwerNoRetraction) :
    ∀ η : ℝ, 0 < η → ∃ ψ : EnergySpace, SmoothOffOriginCoreSupportedIn ψ c.U0 η ∧ ‖ψ‖ < η ∧ (∀ (g : EnergySpace) (x : Space3),
          CenteredBound g x → HasContinuumSolutions (g + tauH x ψ)) ∧
        (∀ g : EnergySpace, ∀ᵐ x : Space3, HasContinuumSolutions (g + tauH x ψ)) := by
  sorry
/-- Theorem 1.1(c): failure of continuum immediate branching is Haar null witnessed by `translationCubeMeasure ψ`; `{ v | HasUniqueSolution v }` is Haar null (implying Haar nullity of Leray--Hopf uniqueness). -/
theorem theorem_1_1c (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs) (ns : GeneralMollifiedNSInputs) (brouwer : BrouwerNoRetraction) :
    ∀ η : ℝ, 0 < η → ∃ ψ : EnergySpace, SmoothOffOriginCoreSupportedIn ψ c.U0 η ∧ ‖ψ‖ < η ∧ (∀ (g : EnergySpace) (x : Space3),
          CenteredBound g x → HasContinuumSolutions (g + tauH x ψ)) ∧
        (∀ g : EnergySpace, ∀ᵐ x : Space3, HasContinuumSolutions (g + tauH x ψ)) ∧ IsHaarNullWitnessed { v : EnergySpace | ¬ HasContinuumSolutions v }
          (translationCubeMeasure ψ) ∧
        IsHaarNull { v : EnergySpace | HasUniqueSolution v } := by
  sorry
/-- Theorem 1.1 extra consequence (d): initial velocities admitting continuum immediate branching are dense in `H`. -/
theorem theorem_1_1d (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs) (ns : GeneralMollifiedNSInputs) (brouwer : BrouwerNoRetraction) :
    Dense { v : EnergySpace | HasContinuumSolutions v } := by
  sorry
/-! ## Section 7: Independent Local Parameters and Infinite Hausdorff Dimension (Corollary 7.1) -/
/-- Section 7 (`m ≥ 1` separated qualifying centers, matched `ψ_i`, `T > 0`): quantitative space-time `L²` Holder separation and `dimH(S_T(g + ∑ ψ_i)) ≥ m (a - λ) / (a + 3/4)`. -/
theorem sec7_holder_and_dimH_lower_bound (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs)
    (ns : GeneralMollifiedNSInputs) (brouwer : BrouwerNoRetraction) (a : ℝ) (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4) (sp : SpectralSplitAt c a)
    (θ : SmoothRadialCutoff) {m : ℕ} (hm : 1 ≤ m) (cfg : SeparatedCenters m) (psiAt : Fin m → EnergySpace)
    (hpsi : ∀ i : Fin m, ((psiAt i).1 : Space3 → Space3) =ᵐ[volume] fun x => localizedField c.U0 (θ.dilate (cfg.radii i)) (x - cfg.centers i))
    (g : EnergySpace) (hg : ∀ i : Fin m, CenteredBound g (cfg.centers i)) : ∀ T : ℝ, 0 < T →
      (∃ (u_fam : (Fin m → Set.Icc (-1 : ℝ) 1) → SpaceTimeL2 T) (c_T : ℝ), 0 < c_T ∧ (∀ b, u_fam b ∈ SolutionSetOn T (g + ∑ i : Fin m, psiAt i)) ∧
        (∀ b b' : Fin m → Set.Icc (-1 : ℝ) 1, c_T * (dist (fun i : Fin m => (b i).1) (fun i : Fin m => (b' i).1)) ^ ((a + (3 : ℝ) / 4) / (a - c.lam)) ≤
            ‖u_fam b - u_fam b'‖)) ∧
      (m : ℝ≥0∞) * ENNReal.ofReal ((a - c.lam) / (a + (3 : ℝ) / 4)) ≤ dimH (SolutionSetOn T (g + ∑ i : Fin m, psiAt i)) := by
  sorry
/-- Corollary 7.1: single small `Ψ ∈ H` with essential support strictly inside `B_η(0)` whose translation cube measure witnesses prevalence of `dimH(S_T(v)) = ∞` for all `T > 0`. -/
theorem corollary_7_1 (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs) (ns : GeneralMollifiedNSInputs) (brouwer : BrouwerNoRetraction) :
    ∀ η : ℝ, 0 < η → ∃ Ψ : EnergySpace, HasSupportStrictlyInBall Ψ η ∧ ‖Ψ‖ < η ∧ IsPrevalentWitnessed { v : EnergySpace | HasInfiniteDimSolutions v }
          (translationCubeMeasure Ψ) := by
  sorry

end NavierStokesPrevalence
