-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.Support

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff
open MeasureTheory Filter Topology

/-! ## Euclidean 3-Space, Smooth Compact Tests, and Differential Operators -/

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The real Hilbert space `L²(ℝ³; ℝ³)` of square-integrable vector fields. -/
abbrev L2Field : Type := MeasureTheory.Lp Space3 2 (volume : Measure Space3)

/-- Smooth (`C^∞`) compactly supported scalar test functions on `ℝ³`. -/
def IsSmoothCompactScalar (φ : Space3 → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

/-- Smooth (`C^∞`) compactly supported vector test functions on `ℝ³`. -/
def IsSmoothCompactVec (η : Space3 → Space3) : Prop :=
  ContDiff ℝ ∞ η ∧ HasCompactSupport η

/-- Coordinate basis vector `e_i` in `ℝ³`. -/
noncomputable def basis3 (i : Fin 3) : Space3 :=
  EuclideanSpace.single i (1 : ℝ)

/-- Partial derivative `∂_i f(x)` of a scalar function on `ℝ³`. -/
noncomputable def partialDerivScalar (i : Fin 3) (φ : Space3 → ℝ) (x : Space3) : ℝ :=
  fderiv ℝ φ x (basis3 i)

/-- Partial derivative `∂_i v(x)` of a vector field on `ℝ³`. -/
noncomputable def partialDerivVec (i : Fin 3) (v : Space3 → Space3) (x : Space3) : Space3 :=
  fderiv ℝ v x (basis3 i)

/-- Gradient `∇φ(x)` of a scalar function on `ℝ³`. -/
noncomputable def gradScalar (φ : Space3 → ℝ) (x : Space3) : Space3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => partialDerivScalar i φ x)

/-- Spatial divergence `div v(x) = ∑_i ∂_i v_i(x)` of a vector field on `ℝ³`. -/
noncomputable def divVec (v : Space3 → Space3) (x : Space3) : ℝ :=
  ∑ i : Fin 3, partialDerivScalar i (fun y => v y i) x

/-- Standard three-dimensional cross product `a × b` on `ℝ³`. -/
noncomputable def cross3 (a b : Space3) : Space3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i =>
    match i with
    | ⟨0, _⟩ => a 1 * b 2 - a 2 * b 1
    | ⟨1, _⟩ => a 2 * b 0 - a 0 * b 2
    | ⟨2, _⟩ => a 0 * b 1 - a 1 * b 0

/-- Standard three-dimensional curl `(∇ × v)(x)` on `ℝ³`. -/
noncomputable def curlVec (v : Space3 → Space3) (x : Space3) : Space3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i =>
    match i with
    | ⟨0, _⟩ =>
        partialDerivScalar 1 (fun y => v y 2) x - partialDerivScalar 2 (fun y => v y 1) x
    | ⟨1, _⟩ =>
        partialDerivScalar 2 (fun y => v y 0) x - partialDerivScalar 0 (fun y => v y 2) x
    | ⟨2, _⟩ =>
        partialDerivScalar 0 (fun y => v y 1) x - partialDerivScalar 1 (fun y => v y 0) x

/-- Spatial Laplacian `Δφ(x) = ∑_i ∂_i² φ(x)` of a scalar function on `ℝ³`. -/
noncomputable def laplacianScalar (φ : Space3 → ℝ) (x : Space3) : ℝ :=
  divVec (gradScalar φ) x

/-- Componentwise spatial Laplacian `Δv(x)` of a vector field on `ℝ³`. -/
noncomputable def laplacianVec (v : Space3 → Space3) (x : Space3) : Space3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i =>
    laplacianScalar (fun y => v y i) x

/-- Smooth compactly supported divergence-free vector test functions on `ℝ³`. -/
def IsSmoothCompactSolenoidal (η : Space3 → Space3) : Prop :=
  IsSmoothCompactVec η ∧ ∀ x : Space3, divVec η x = 0

/-- Tensor product `(v ⊗ w)_{ik} = v_i w_k`. -/
def outerProd (v w : Space3) (i k : Fin 3) : ℝ :=
  v i * w k

/-! ## The Solenoidal Energy Space `H = L²_σ(ℝ³)` -/

/-- Distributional divergence-free condition in `L²(ℝ³; ℝ³)`:
`∫ ⟨u(x), ∇φ(x)⟩ dx = 0` for all `φ ∈ C_c^∞(ℝ³)`. -/
def IsWeaklyDivFree (u : L2Field) : Prop :=
  ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ →
    ∫ x : Space3, inner ℝ (u x) (gradScalar φ x) = 0

/-- Helper: `gradScalar φ` is continuous with compact support for `φ ∈ C_c^∞(ℝ³)`, hence in `L²`. -/
lemma continuous_gradScalar_of_smooth {φ : Space3 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (gradScalar φ) := by
  have hf : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hcomp : ∀ i : Fin 3, Continuous (fun x : Space3 => partialDerivScalar i φ x) := by
    intro i
    exact (ContinuousLinearMap.apply ℝ ℝ (basis3 i)).continuous.comp hf
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi hcomp)

lemma hasCompactSupport_gradScalar {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) :
    HasCompactSupport (gradScalar φ) := by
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
  have hg : MemLp (gradScalar φ) 2 volume :=
    (continuous_gradScalar_of_smooth hφ.1).memLp_of_hasCompactSupport
      (hasCompactSupport_gradScalar hφ)
  have hL2 : Integrable (fun x : Space3 => inner ℝ (u x) ((hg.toLp (gradScalar φ)) x)) :=
    L2.integrable_inner u (hg.toLp (gradScalar φ))
  refine hL2.congr ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

/-- The real subspace `H = L²_σ(ℝ³)` of square-integrable divergence-free velocity fields. -/
def SolenoidalSubmodule : Submodule ℝ L2Field where
  carrier := { u : L2Field | IsWeaklyDivFree u }
  zero_mem' := by
    intro φ _
    have h0 :
        (fun x : Space3 => inner ℝ ((0 : L2Field) x) (gradScalar φ x)) =ᵐ[volume]
          (fun _ : Space3 => (0 : ℝ)) := by
      filter_upwards [Lp.coeFn_zero Space3 2 (volume : Measure Space3)] with x hx
      rw [hx, Pi.zero_apply, inner_zero_left]
    rw [integral_congr_ae h0, integral_zero]
  add_mem' := by
    intro u v hu hv φ hφ
    have hadd :
        (fun x : Space3 => inner ℝ ((u + v : L2Field) x) (gradScalar φ x)) =ᵐ[volume]
          (fun x : Space3 =>
            inner ℝ (u x) (gradScalar φ x) + inner ℝ (v x) (gradScalar φ x)) := by
      filter_upwards [Lp.coeFn_add u v] with x hx
      rw [hx, Pi.add_apply, inner_add_left]
    rw [integral_congr_ae hadd,
      integral_add (integrable_inner_gradScalar u hφ) (integrable_inner_gradScalar v hφ),
      hu φ hφ, hv φ hφ, add_zero]
  smul_mem' := by
    intro c u hu φ hφ
    have hsmul :
        (fun x : Space3 => inner ℝ ((c • u : L2Field) x) (gradScalar φ x)) =ᵐ[volume]
          (fun x : Space3 => c * inner ℝ (u x) (gradScalar φ x)) := by
      filter_upwards [Lp.coeFn_smul c u] with x hx
      rw [hx, Pi.smul_apply, real_inner_smul_left]
    rw [integral_congr_ae hsmul, integral_const_mul, hu φ hφ, mul_zero]

/-- The real Hilbert space `H = L²_σ(ℝ³)` of divergence-free finite-energy velocity fields. -/
abbrev EnergySpace : Type := ↥SolenoidalSubmodule

/-- Borel measurable structure on the real Hilbert space `H = L²_σ(ℝ³)`. -/
noncomputable instance instMeasurableSpaceEnergySpace : MeasurableSpace EnergySpace :=
  borel EnergySpace

instance instBorelSpaceEnergySpace : BorelSpace EnergySpace := ⟨rfl⟩

/-! ## Spatial Translation `τ_x ψ = ψ(· - x)` on `L²(ℝ³)` and `H` -/

/-- Spatial translation `(τ_x u)(y) = u(y - x)` on `L²(ℝ³; ℝ³)`. -/
noncomputable def tauL2 (x : Space3) (u : L2Field) : L2Field :=
  (Lp.memLp u |>.comp_measurePreserving (measurePreserving_sub_right volume x)).toLp
    (fun y => u (y - x))

lemma tauL2_ae (x : Space3) (u : L2Field) :
    (tauL2 x u : Space3 → Space3) =ᵐ[volume] fun y => u (y - x) :=
  MemLp.coeFn_toLp _

lemma isWeaklyDivFree_tauL2 (x : Space3) {u : L2Field} (hu : IsWeaklyDivFree u) :
    IsWeaklyDivFree (tauL2 x u) := by
  intro φ hφ
  have h1 :
      (fun y : Space3 => inner ℝ ((tauL2 x u) y) (gradScalar φ y)) =ᵐ[volume]
        (fun y : Space3 => inner ℝ (u (y - x)) (gradScalar φ y)) := by
    filter_upwards [tauL2_ae x u] with y hy
    simp [hy]
  rw [integral_congr_ae h1]
  have hshift :
      ∫ y : Space3, inner ℝ (u (y - x)) (gradScalar φ y) =
        ∫ z : Space3, inner ℝ (u z) (gradScalar φ (z + x)) := by
    simpa [sub_eq_add_neg, add_assoc] using
      (integral_sub_right_eq_self (μ := (volume : Measure Space3))
        (fun y : Space3 => inner ℝ (u (y - x)) (gradScalar φ y)) (-x)).symm
  rw [hshift]
  let ψ : Space3 → ℝ := fun z => φ (z + x)
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    hφ.1.comp (contDiff_id.add contDiff_const)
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

/-- Spatial translation `τ_x ψ = ψ(· - x)` acting on `H = L²_σ(ℝ³)`. -/
noncomputable def tauH (x : Space3) (ψ : EnergySpace) : EnergySpace :=
  ⟨tauL2 x ψ.1, show IsWeaklyDivFree (tauL2 x ψ.1) from isWeaklyDivFree_tauL2 x ψ.2⟩

/-! ## Centered Background Bound (Eq. (2)), Support, Smoothness Off Origin, and Prevalence -/

/-- Explicit bound `C` in the centered background condition (Eq. (2)):
`r⁻³ ∫_{B_r(x)} |g|² ≤ C` for all `0 < r ≤ 1`. -/
def CenteredBoundVal (g : EnergySpace) (x : Space3) (C : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ 1 →
    r ^ (-(3 : ℝ)) * ∫ y in Metric.ball x r, ‖(g.1 : Space3 → Space3) y‖ ^ 2 ≤ C

/-- The centered background condition (Eq. (2)):
`sup_{0 < r ≤ 1} r⁻³ ∫_{B_r(x)} |g|² < ∞`. -/
def CenteredBound (g : EnergySpace) (x : Space3) : Prop :=
  ∃ C : ℝ, CenteredBoundVal g x C

/-- Essential support of `Ψ ∈ H` lies strictly inside the open ball `B_η(0)`:
there exists `0 < r < η` such that `Ψ` vanishes a.e. outside `B_r(0)`. -/
def HasSupportStrictlyInBall (Ψ : EnergySpace) (η : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < η ∧
    ∀ᵐ x : Space3, x ∉ Metric.ball (0 : Space3) r → (Ψ.1 : Space3 → Space3) x = 0

/-- `ψ ∈ H` has a representative smooth away from the origin with topological support
contained in the open ball `B_η(0)` and agreeing with the nonzero homogeneous degree `-1`
leading field `U0` on a punctured neighborhood of the origin. -/
def SmoothOffOriginCoreSupportedIn (ψ : EnergySpace) (U0 : Space3 → Space3) (η : ℝ) : Prop :=
  ∃ f : Space3 → Space3,
    (∀ᵐ x : Space3, (ψ.1 : Space3 → Space3) x = f x) ∧
    ContDiffOn ℝ ∞ f ({(0 : Space3)}ᶜ) ∧
    tsupport f ⊆ Metric.ball (0 : Space3) η ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Space3, x ∈ Metric.ball (0 : Space3) δ → x ≠ 0 → f x = U0 x

/-- A Borel probability measure on `H` with compact support (`∃ K` compact with `μ(Kᶜ) = 0`). -/
def IsCompactlySupportedProb (μ : Measure EnergySpace) : Prop :=
  IsProbabilityMeasure μ ∧ ∃ K : Set EnergySpace, IsCompact K ∧ μ Kᶜ = 0

/-- Haar-null subset of `H` (Hunt--Sauer--Yorke 1992): contained in a Borel set `E`
for which a compactly supported Borel probability measure `μ` satisfies `μ(E + h) = 0`
for every `h ∈ H`. -/
def IsHaarNull (S : Set EnergySpace) : Prop :=
  ∃ E : Set EnergySpace, S ⊆ E ∧ MeasurableSet E ∧
    ∃ μ : Measure EnergySpace, IsCompactlySupportedProb μ ∧
      ∀ h : EnergySpace, μ ((fun u : EnergySpace => u + h) '' E) = 0

/-- Witnessed Haar-null subset: explicitly exposes the compactly supported probability measure `μ`. -/
def IsHaarNullWitnessed (S : Set EnergySpace) (μ : Measure EnergySpace) : Prop :=
  IsCompactlySupportedProb μ ∧
    ∃ E : Set EnergySpace, S ⊆ E ∧ MeasurableSet E ∧
      ∀ h : EnergySpace, μ ((fun u : EnergySpace => u + h) '' E) = 0

/-- A subset of `H` is prevalent if its complement is Haar null. -/
def IsPrevalent (S : Set EnergySpace) : Prop :=
  IsHaarNull Sᶜ

/-- A subset of `H` is prevalent with an explicit compactly supported probability measure witness `μ`. -/
def IsPrevalentWitnessed (S : Set EnergySpace) (μ : Measure EnergySpace) : Prop :=
  IsHaarNullWitnessed Sᶜ μ

/-- The closed unit cube `[0, 1]³ ⊂ ℝ³`. -/
def unitCube3 : Set Space3 :=
  { x : Space3 | ∀ i : Fin 3, x i ∈ Set.Icc (0 : ℝ) 1 }

/-- Pushforward of Lebesgue measure restricted to `[0, 1]³` under `x ↦ τ_x ψ`. -/
noncomputable def translationCubeMeasure (ψ : EnergySpace) : Measure EnergySpace :=
  Measure.map (fun x : Space3 => tauH x ψ) (volume.restrict unitCube3)

end NavierStokesPrevalence
