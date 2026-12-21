-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.CitedCIJP
public import NavierStokesPrevalence.Defs.NavierStokes
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.NormedSpace

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! ## Concrete PDE Equations, Compact-Test Projections, and Centered Energy

All paper-specific objects below are defined directly from the printed equations:
- linearized equation (4) tied to `c.U` and `uStar c`, with solenoidality and local `L²`
  on the closed interval `[σ, S]`,
- strongly continuous linearized semigroup `T(τ)` tied to `c.U` and `H¹`-regular `F`,
- compact-test projection `P` built from explicit smooth compactly supported solenoidal tests
  (strictly distinct from the Riesz spectral projection `Q`),
- spatial mollifier `J_h` and regularized Navier--Stokes equation (8) with concrete
  approximate profile `V` and concrete defect tensor `D`,
- centered energy functional `E_r(t)` (Eq. (10)) and rescaled coordinate `P Y(t)`.

External input structures state only standard textbook theorems (Brouwer 1911; Leray 1934;
Kato 1966 / Reed--Simon Vol. I; Ladyzhenskaya 1969 / Evans; Caffarelli--Kohn--Nirenberg 1982). -/

/-- Brouwer's no-retraction theorem (1911) on the closed unit ball of a nontrivial
finite-dimensional real normed space (applies both to `(F, |·|_*)` and `(Fin m → F, max_i |·|_*)`). -/
def BrouwerNoRetraction : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (r : E → E),
    ContinuousOn r (Metric.closedBall (0 : E) 1) →
    (∀ x ∈ Metric.closedBall (0 : E) 1, ‖r x‖ = 1) →
    (∀ x ∈ Metric.sphere (0 : E) 1, r x = x) →
    False

/-! ## Concrete Smooth Radial Cutoff and Spatial Mollifier Kernel -/

/-- Smooth radial cutoff function `θ_1 : ℝ³ → ℝ`, `0` on `B_{1/2}` and `1` outside `B_1`. -/
structure SmoothRadialCutoff where
  theta : Space3 → ℝ
  smooth : ContDiff ℝ ∞ theta
  zero_inner : ∀ x : Space3, ‖x‖ ≤ (1 / 2 : ℝ) → theta x = 0
  one_outer : ∀ x : Space3, 1 ≤ ‖x‖ → theta x = 1

/-- Dilated cutoff `θ_ρ(x) = θ_1(x / ρ)` for `ρ > 0`. -/
noncomputable def SmoothRadialCutoff.dilate (θ : SmoothRadialCutoff) (ρ : ℝ) (x : Space3) : ℝ :=
  θ.theta (ρ⁻¹ • x)

/-- Smooth nonnegative spatial mollifier kernel `j ∈ C_c^∞(B_1)` with `∫ j = 1` (Section 4). -/
structure MollifierKernel where
  j : Space3 → ℝ
  smooth : ContDiff ℝ ∞ j
  nonneg : ∀ x : Space3, 0 ≤ j x
  supp_ball : tsupport j ⊆ Metric.ball (0 : Space3) 1
  integral_one : ∫ x : Space3, j x = 1

/-- Spatial mollification `(J_h w)(x) = ∫ h⁻³ j((x - y) / h) w(y) dy` for `h > 0`. -/
noncomputable def mollify (ker : MollifierKernel) (h : ℝ) (w : Space3 → Space3) (x : Space3) :
    Space3 :=
  ∫ y : Space3, (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • (x - y))) • w y

/-! ## Concrete Linearized Equation (4) and Compact-Test Projection `P` (Section 3) -/

/-- Distributional forced linear heat-Stokes equation on `[σ, S] × ℝ³`:
`∂_s z - Δ z + div G + ∇ p = 0`, `div z = 0`, with genuine local `L²(B_R)` membership and
weak divergence-free condition at EVERY `s ∈ [σ, S]` (including both endpoints). -/
def SatisfiesForcedHeatEq
    (σ S : ℝ) (G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (z : ℝ → Space3 → Space3) : Prop :=
  (∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R →
    MemLp (z s) 2 (volume.restrict (Metric.ball (0 : Space3) R))) ∧
  (∀ s ∈ Set.Icc σ S, ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ →
    ∫ y : Space3, inner ℝ (z s y) (gradScalar φ y) = 0) ∧
  (∀ η : ℝ × Space3 → Space3,
    ContDiff ℝ ∞ η →
    HasCompactSupport η →
    tsupport η ⊆ Set.Ioo σ S ×ˢ (Set.univ : Set Space3) →
    (∀ s : ℝ, ∀ y : Space3, divVec (fun x => η (s, x)) y = 0) →
    ∫ s in Set.Ioo σ S, ∫ y : Space3,
      (-inner ℝ (z s y) (timeDerivVec η s y + laplacianVec (fun x => η (s, x)) y)
        - ∑ i : Fin 3, ∑ k : Fin 3,
            G s y i k * partialDerivScalar k (fun x => η (s, x) i) y) = 0)

/-- The linearized Navier--Stokes drift tensor `G = u_* ⊗ z + z ⊗ u_*`. -/
noncomputable def linearDriftTensor
    (c : CIJPProfileData) (z : ℝ → Space3 → Space3) (s : ℝ) (y : Space3) (i k : Fin 3) : ℝ :=
  outerProd (uStar c s y) (z s y) i k + outerProd (z s y) (uStar c s y) i k

/-- Distributional linearized Navier--Stokes equation (4) at `u_*` on `[σ, S] × ℝ³`,
including local `L²` and solenoidality at both endpoints `σ` and `S`. -/
def SatisfiesLinearizedEq (c : CIJPProfileData) (σ S : ℝ) (z : ℝ → Space3 → Space3) : Prop :=
  SatisfiesForcedHeatEq σ S (linearDriftTensor c z) z

/-- Weak pairing `⟨ℒ f, η⟩` of the similarity-variable linearized operator
`ℒ f = Δ f + ½ y · ∇ f + ½ f - ℙ div(U ⊗ f + f ⊗ U)` with a smooth compactly supported
solenoidal test `η` (integrated by parts onto `η`). -/
noncomputable def linearOpWeakPairing (c : CIJPProfileData) (f η : Space3 → Space3) : ℝ :=
  ∫ y : Space3,
    (inner ℝ (f y) (laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - η y)
      + ∑ i : Fin 3, ∑ k : Fin 3,
          (outerProd (c.U y) (f y) i k + outerProd (f y) (c.U y) i k) *
            partialDerivScalar k (fun x => η x i) y)

/-- Explicit finite-dimensional compact-test projection `P` onto `F` constructed from smooth
compactly supported solenoidal test functions dual to a basis of `F` (Section 3.1).
Acts on arbitrary locally square-integrable fields `Space3 → Space3` and is distinct from `Q`. -/
structure CompactTestProjection
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (embed : F →ₗᵢ[ℝ] EnergySpace) where
  dim : ℕ
  basis : Fin dim → F
  tests : Fin dim → Space3 → Space3
  tests_solenoidal : ∀ k : Fin dim, IsSmoothCompactSolenoidal (tests k)
  dual_pairing : ∀ k l : Fin dim,
    ∫ y : Space3, inner ℝ ((embed (basis l)).1 y) (tests k y) = if k = l then 1 else 0
  span_eq_top : Submodule.span ℝ (Set.range basis) = ⊤

/-- Apply the compact-test projection `P` to any locally square-integrable vector field `u`. -/
noncomputable def CompactTestProjection.apply
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {embed : F →ₗᵢ[ℝ] EnergySpace}
    (proj : CompactTestProjection F embed) (u : Space3 → Space3) : F :=
  ∑ k : Fin proj.dim, (∫ y : Space3, inner ℝ (u y) (proj.tests k y)) • proj.basis k

/-- Spectral decomposition of the strongly continuous linearized semigroup `T(τ)` for `c.U`
at exponent `a ∈ (λ, 1/4)`. Tied directly to `c.U` via strong continuity at `τ = 0`, Eq. (4),
weak operator `ℒ`, and genuine `H¹` weak-gradient regularity on `F`.
Explicitly permits the trivial fast subspace (`Subsingleton F`, i.e., `F = {0}`). -/
structure SpectralSplitAt (c : CIJPProfileData) (a : ℝ) where
  /-- Strongly continuous linearized semigroup `T(τ)` on `H` for `τ ≥ 0`. -/
  T : ℝ → EnergySpace →L[ℝ] EnergySpace
  T_zero : T 0 = ContinuousLinearMap.id ℝ EnergySpace
  T_add : ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → T (τ₁ + τ₂) = (T τ₁).comp (T τ₂)
  /-- Strong continuity of `T(τ)` on `[0, ∞)` (in particular `T(τ) u → u` as `τ ↓ 0`). -/
  T_strong_cont : ∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0)
  /-- `T(τ)` solves the linearized Navier--Stokes equation (4) for `c.U` on `[1, S]`. -/
  T_solves_linearized : ∀ (u : EnergySpace) (S : ℝ), 1 < S →
    SatisfiesLinearizedEq c 1 S
      (fun s x => (Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • x))
  /-- Real finite-dimensional spectral subspace `F` for `|ζ| > e^a` (may be trivial, `Subsingleton F`). -/
  F : Type
  F_normed : NormedAddCommGroup F
  F_inner : InnerProductSpace ℝ F
  F_finiteDim : FiniteDimensional ℝ F
  /-- Isometric inclusion of `F` into `H = L²_σ(ℝ³)`. -/
  embed : F →ₗᵢ[ℝ] EnergySpace
  /-- Riesz spectral projection `Q : H →L[ℝ] F` onto `F` (distinct from compact-test `P`). -/
  Q : EnergySpace →L[ℝ] F
  Q_idem_on_F : ∀ f : F, Q (embed f) = f
  Q_comm_T : ∀ τ : ℝ, 0 ≤ τ → ∀ u : EnergySpace,
    T τ (embed (Q u)) = embed (Q (T τ u))
  /-- Slow-mode decay on `(I - Q) H` (Eq. (5)): `‖T(n)(u - embed (Q u))‖ ≤ C_slow e^{(a - δ_0) n} ‖u‖`. -/
  C_slow : ℝ
  C_slow_pos : 0 < C_slow
  delta0 : ℝ
  delta0_pos : 0 < delta0
  slow_decay : ∀ (n : ℕ) (u : EnergySpace),
    ‖T (n : ℝ) (u - embed (Q u))‖ ≤ C_slow * Real.exp ((a - delta0) * (n : ℝ)) * ‖u‖
  /-- Finite-dimensional generator matrix `L : F →L[ℝ] F` (`T(τ)|_F = e^{τ L}` for `τ ≥ 0`). -/
  L : F →L[ℝ] F
  T_on_F : ∀ (τ : ℝ), 0 ≤ τ → ∀ (f : F), T τ (embed f) = embed (NormedSpace.exp (τ • L) f)
  /-- `L` agrees with the actual linearized operator `ℒ` on smooth compact solenoidal tests. -/
  L_eq_scriptL : ∀ (f : F) (η : Space3 → Space3), IsSmoothCompactSolenoidal η →
    ∫ y : Space3, inner ℝ ((embed (L f)).1 y) (η y) =
      linearOpWeakPairing c (embed f).1 η
  /-- Spectral gap `Re spec(L) > a`: exponential decay of `e^{-r (L - a I)}` on `F`. -/
  C_exp : ℝ
  C_exp_pos : 0 < C_exp
  gamma_exp : ℝ
  gamma_exp_pos : 0 < gamma_exp
  exp_decay : ∀ (r : ℝ), 0 ≤ r → ∀ f : F,
    ‖NormedSpace.exp ((-r) • (L - a • ContinuousLinearMap.id ℝ F)) f‖ ≤
      C_exp * Real.exp (-gamma_exp * r) * ‖f‖
  /-- Explicit compact-test projection `P` onto `F` (distinct from `Q`). -/
  proj : CompactTestProjection F embed
  /-- Genuine `F ⊆ H¹` regularity: every `f ∈ F` has a weak spatial gradient in `L²(ℝ³)` bounded
  by `C_H1 ‖f‖²`. -/
  C_H1 : ℝ
  C_H1_pos : 0 < C_H1
  F_in_H1 : ∀ f : F, ∃ gradF : Space3 → Fin 3 → Space3,
    (∀ i : Fin 3, MemLp (fun x : Space3 => gradF x i) 2 (volume : Measure Space3)) ∧
    (∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
      ∫ x : Space3, inner ℝ (gradF x i) (η x) =
        -(∫ x : Space3, inner ℝ ((embed f).1 x) (partialDerivVec i η x))) ∧
    (∫ x : Space3, ∑ i : Fin 3, ‖gradF x i‖ ^ 2) ≤ C_H1 * ‖f‖ ^ 2

attribute [instance] SpectralSplitAt.F_normed SpectralSplitAt.F_inner SpectralSplitAt.F_finiteDim

/-- The embedded spectral subspace `embed(F) ⊆ H`. -/
def SpectralSplitAt.subspace {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a) :
    Set EnergySpace :=
  Set.range sp.embed

/-- The compact-test projection `P` of `sp`. -/
noncomputable def SpectralSplitAt.P {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a) :
    (Space3 → Space3) → sp.F :=
  sp.proj.apply

/-- The shifted generator `A = L - a I` on the finite-dimensional fast subspace `F`. -/
noncomputable def SpectralSplitAt.A {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a) :
    sp.F →L[ℝ] sp.F :=
  sp.L - a • ContinuousLinearMap.id ℝ sp.F

/-- The squared expanding Lyapunov norm `|f|_*² = ∫_0^∞ ‖e^{-r A} f‖₂² dr` (Section 3). -/
noncomputable def SpectralSplitAt.lyapNormSq {c : CIJPProfileData} {a : ℝ}
    (sp : SpectralSplitAt c a) (f : sp.F) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), ‖NormedSpace.exp ((-r) • sp.A) f‖ ^ 2

/-- The expanding Lyapunov norm `|f|_* = √(∫_0^∞ ‖e^{-r A} f‖₂² dr)` on `F` (Section 3). -/
noncomputable def SpectralSplitAt.lyapNorm {c : CIJPProfileData} {a : ℝ}
    (sp : SpectralSplitAt c a) (f : sp.F) : ℝ :=
  Real.sqrt (sp.lyapNormSq f)

/-- The expanding Lyapunov inner product `(f, g)_* = ∫_0^∞ ⟨e^{-r A} f, e^{-r A} g⟩₂ dr` on `F`. -/
noncomputable def SpectralSplitAt.lyapInner {c : CIJPProfileData} {a : ℝ}
    (sp : SpectralSplitAt c a) (f g : sp.F) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ),
    inner ℝ (NormedSpace.exp ((-r) • sp.A) f) (NormedSpace.exp ((-r) • sp.A) g)

/-! ## Concrete Regularized Navier--Stokes Equation (8) and Centered Energy (10) -/

/-- A finite collection of `m` separated centers `x_1, ..., x_m` with pairwise disjoint
closed cutoff balls `closedBall (x_i) (ρ_i)`. -/
structure SeparatedCenters (m : ℕ) where
  centers : Fin m → Space3
  radii : Fin m → ℝ
  radii_pos : ∀ i : Fin m, 0 < radii i
  disjoint_balls : ∀ i j : Fin m, i ≠ j →
    Disjoint (Metric.closedBall (centers i) (radii i)) (Metric.closedBall (centers j) (radii j))

/-- Sum of `m` translated approximate profiles `V_b(t, x) = ∑_i V_{b_i}(t, x - x_i)`. -/
noncomputable def multiApproxProfile
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (b : Fin m → Set.Icc (-1 : ℝ) 1) (t : ℝ) (x : Space3) : Space3 :=
  ∑ i : Fin m,
    approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i)

/-- Sum of `m` translated defect tensors plus the cross-interaction tensor `∑_{i ≠ j} V_i ⊗ V_j`
(Section 2 and Section 7). -/
noncomputable def multiDefectTensor
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (b : Fin m → Set.Icc (-1 : ℝ) 1) (t : ℝ) (x : Space3) (p q : Fin 3) : ℝ :=
  (∑ i : Fin m, defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p q) +
  (∑ i : Fin m, ∑ j : Fin m,
    if i = j then 0
    else outerProd
      (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
      (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q)

/-- Concrete distributional regularized equation (8) on `[ε, 1]` with mollifier `J_h`,
drift `V`, forcing tensor `D`, and initial datum `w(ε) = w0`:
`∂_t w - Δ w + div(w ⊗ J_h w + w ⊗ V + V ⊗ w + D) + ∇ p = 0`, `div w = 0`. -/
structure IsRegularizedSolution
    (ker : MollifierKernel)
    (V : ℝ → Space3 → Space3) (D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ)
    (w0 : EnergySpace) (ε h : ℝ)
    (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ) : Prop where
  continuous_H : ContinuousOn w (Set.Icc ε 1)
  init_eq : w ε = w0
  grad_memLp2 : ∀ i : Fin 3,
    MemLp (fun tx : ℝ × Space3 => gradW tx.1 tx.2 i) 2
      ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3))
  weak_grad : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε 1)),
    ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
      ∫ x : Space3, inner ℝ (gradW t x i) (η x) =
        -(∫ x : Space3, inner ℝ ((w t).1 x) (partialDerivVec i η x))
  pressure_memLp2 :
    MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3))
  distributional_eq :
    ∀ η : ℝ × Space3 → Space3,
      ContDiff ℝ ∞ η →
      HasCompactSupport η →
      tsupport η ⊆ Set.Ioo ε 1 ×ˢ (Set.univ : Set Space3) →
      ∫ t in Set.Ioo ε 1, ∫ x : Space3,
        (-inner ℝ ((w t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              (outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k
                + outerProd ((w t).1 x) (V t x) i k
                + outerProd (V t x) ((w t).1 x) i k
                + D t x i k) *
                partialDerivScalar k (fun y => η (t, y) i) x
          - p t x * divVec (fun y => η (t, y)) x) = 0
  energy_identity : ∀ t : ℝ, t ∈ Set.Icc ε 1 →
    (1 / 2 : ℝ) * ‖w t‖ ^ 2 + ∫ q in Set.Ioo ε t, ∫ x : Space3, gradNormSq gradW q x =
      (1 / 2 : ℝ) * ‖w0‖ ^ 2 +
        ∫ q in Set.Ioo ε t, ∫ x : Space3,
          ∑ i : Fin 3, ∑ k : Fin 3,
            (outerProd ((w q).1 x) (V q x) i k
              + outerProd (V q x) ((w q).1 x) i k
              + D q x i k) * (gradW q x k) i

/-- Concrete centered energy functional `E_r(t)` (Eq. (10)) around `center` on `[ε, t]`:
`E_r(t) = r^{-2d} (sup_{ε ≤ q ≤ t} ∫_{B_r(center)} |w(q)|² + ∫_ε^t ∫_{B_r(center)} |∇w|²)`. -/
noncomputable def centeredEnergy
    (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3)
    (center : Space3) (a ε r t : ℝ) : ℝ :=
  r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) *
    (sSup { val : ℝ | ∃ q ∈ Set.Icc ε t,
              val = ∫ y in Metric.ball center r, ‖(w q).1 y‖ ^ 2 } +
     ∫ q in Set.Ioo ε t, ∫ y in Metric.ball center r, gradNormSq gradW q y)

/-- Running supremum `sup_{r ≥ √t} E_r(t)` around `center`. -/
noncomputable def supCenteredEnergy
    (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3)
    (center : Space3) (a ε t : ℝ) : ℝ :=
  sSup { val : ℝ | ∃ r : ℝ, Real.sqrt t ≤ r ∧ val = centeredEnergy w gradW center a ε r t }

/-- Concrete rescaled test coordinate `P Y_i(t) = P [ t^{1/2 - a} w(t, center + √t ·) ] ∈ F`. -/
noncomputable def rescaledProjCoord
    {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    (w : ℝ → EnergySpace) (center : Space3) (t : ℝ) : sp.F :=
  sp.P (fun y : Space3 => t ^ ((1 : ℝ) / 2 - a) • (w t).1 (center + Real.sqrt t • y))

/-- Concrete local `L²` growth bound (Eq. (6)) for a local weak solution `z` of Eq. (4). -/
def HasLinearGrowthBound (a σ S C_grow : ℝ) (z : ℝ → Space3 → Space3) : Prop :=
  ∀ s : ℝ, σ ≤ s → s ≤ S → ∀ R : ℝ, Real.sqrt s ≤ R → 0 < R →
    ∫ y in Metric.ball (0 : Space3) R, ‖z s y‖ ^ 2 ≤
      (C_grow * R ^ ((1 : ℝ) / 2 + 2 * a)) ^ 2

/-- Concrete weak initial trace of `z` at `s = σ` against compact smooth solenoidal tests:
`0` if `σ = 0`, and `σ^{a - 1/2} f(· / √σ)` if `σ > 0` with `initF = some f`. -/
def HasLinearInitialTrace
    {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    (σ S : ℝ) (z : ℝ → Space3 → Space3) (initF : Option sp.F) : Prop :=
  (σ = 0 ↔ initF = none) ∧
  (∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η →
    ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ (z s y) (η y)) (Set.Icc σ S) ∧
    (σ = 0 → ∫ y : Space3, inner ℝ (z 0 y) (η y) = 0) ∧
    (∀ f : sp.F, initF = some f → 0 < σ →
      ∫ y : Space3, inner ℝ (z σ y) (η y) =
        ∫ y : Space3,
          inner ℝ (σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f).1 ((Real.sqrt σ)⁻¹ • y)) (η y)))

/-! ## General Textbook Functional Analysis & 3D PDE Theorems -/

/-- General textbook analytic Fredholm / Riesz spectral theory (Kato 1966, Ch. III--IV;
Reed--Simon Vol. I, Thm. VI.14) and forced 3D heat / Liouville theory (Ladyzhenskaya 1969;
Evans, Ch. 2), completely independent of any specific profile. -/
structure GeneralHeatAndFredholmInputs where
  /-- General analytic Fredholm & Riesz spectral decomposition on `EnergySpace`:
  for any strongly continuous semigroup `T(τ)` on `H` whose time-one map `T(1)` is a compact
  perturbation of a bounded operator `T0` with `‖T0‖ ≤ e^{-1/4}` (`IsCompactOperator (T 1 - T0)`),
  the moduli `{|ζ| : ζ ∈ spec(T(1)), |ζ| > e^{-1/4}}` form a countable set `specRadii`, and
  every spectral gap `a > -1/4` with `e^a ∉ specRadii` yields a finite-dimensional invariant
  spectral subspace `(F, embed)`, Riesz projection `Q`, slow decay `‖T(n)(I - Q)‖ ≤ C e^{(a - δ_0)n}`,
  and finite-dimensional generator `L` with `Re spec(L) > a`. -/
  analytic_fredholm_riesz :
    ∀ (T : ℝ → EnergySpace →L[ℝ] EnergySpace) (T0 : EnergySpace →L[ℝ] EnergySpace),
      T 0 = ContinuousLinearMap.id ℝ EnergySpace →
      (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → T (τ₁ + τ₂) = (T τ₁).comp (T τ₂)) →
      (∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0)) →
      ‖T0‖ ≤ Real.exp (-(1 : ℝ) / 4) →
      IsCompactOperator (T 1 - T0) →
      ∃ specRadii : Set ℝ, specRadii.Countable ∧
        ∀ a : ℝ, -(1 : ℝ) / 4 < a → Real.exp a ∉ specRadii →
          ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
            (_ : FiniteDimensional ℝ F) (embed : F →ₗᵢ[ℝ] EnergySpace)
            (Q : EnergySpace →L[ℝ] F) (L : F →L[ℝ] F)
            (C_slow delta0 C_exp gamma_exp : ℝ),
            0 < C_slow ∧ 0 < delta0 ∧ 0 < C_exp ∧ 0 < gamma_exp ∧
            (∀ f : F, Q (embed f) = f) ∧
            (∀ τ : ℝ, 0 ≤ τ → ∀ u : EnergySpace, T τ (embed (Q u)) = embed (Q (T τ u))) ∧
            (∀ (n : ℕ) (u : EnergySpace),
              ‖T (n : ℝ) (u - embed (Q u))‖ ≤ C_slow * Real.exp ((a - delta0) * (n : ℝ)) * ‖u‖) ∧
            (∀ (τ : ℝ), 0 ≤ τ → ∀ (f : F), T τ (embed f) = embed (NormedSpace.exp (τ • L) f)) ∧
            (∀ (r : ℝ), 0 ≤ r → ∀ f : F,
              ‖NormedSpace.exp ((-r) • (L - a • ContinuousLinearMap.id ℝ F)) f‖ ≤
                C_exp * Real.exp (-gamma_exp * r) * ‖f‖)
  /-- General 3D free similarity heat semigroup `T_0(τ)` and drift kernel `K_U(h) = T_0(h) ℙ div(U ⊗ · + · ⊗ U)`
  for ANY smooth decaying vector field `U` (`|U(y)| ≤ C / (1 + |y|)`): `‖T_0(τ)‖ ≤ e^{-τ/4}`,
  and `K_U(h)` is compact (`IsCompactOperator`) and norm-continuous for `h > 0` with
  `‖K_U(h)‖ ≤ C_K e^{-h/4} (e^h - 1)^{-1/2}` (Plancherel Hilbert--Schmidt approximation;
  Ladyzhenskaya 1969; Stein). -/
  heat_drift_kernel :
    ∀ (U : Space3 → Space3),
      ContDiff ℝ ∞ U → (∃ C_U : ℝ, 0 < C_U ∧ ∀ y : Space3, ‖U y‖ ≤ C_U / (1 + ‖y‖)) →
      ∃ (T0 : ℝ → EnergySpace →L[ℝ] EnergySpace) (K : ℝ → EnergySpace →L[ℝ] EnergySpace)
        (C_K : ℝ),
        0 < C_K ∧
        T0 0 = ContinuousLinearMap.id ℝ EnergySpace ∧
        (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → T0 (τ₁ + τ₂) = (T0 τ₁).comp (T0 τ₂)) ∧
        (∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T0 τ u) (Set.Ici 0)) ∧
        (∀ τ : ℝ, 0 ≤ τ → ‖T0 τ‖ ≤ Real.exp (-τ / 4)) ∧
        (∀ h : ℝ, 0 < h → IsCompactOperator (K h)) ∧
        ContinuousOn K (Set.Ioi 0) ∧
        (∀ s t : ℝ, 0 ≤ s → 0 < t → K (s + t) = (T0 s).comp (K t)) ∧
        (∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * Real.exp (-h / 4) * (Real.exp h - 1) ^ (-(1 : ℝ) / 2)) ∧
        (∀ (T : ℝ → EnergySpace →L[ℝ] EnergySpace),
          (∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0)) →
          (∀ τ : ℝ, 0 ≤ τ → ∀ u : EnergySpace,
            T τ u = T0 τ u - ∫ r in Set.Ioo (0 : ℝ) τ, K (τ - r) (T r u)) →
          ∀ (u : EnergySpace) (S : ℝ), 1 < S →
            SatisfiesForcedHeatEq 1 S
              (fun s y i k =>
                outerProd ((Real.sqrt s)⁻¹ • U ((Real.sqrt s)⁻¹ • y))
                  ((Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • y)) i k +
                outerProd ((Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • y))
                  ((Real.sqrt s)⁻¹ • U ((Real.sqrt s)⁻¹ • y)) i k)
              (fun s x => (Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • x)))
  /-- General Banach-space Volterra integral semigroup & compactness of `T(1) - T_0(1)`
  (Pazy, *Semigroups of Linear Operators*, Ch. 3; Hille--Phillips):
  for any strongly continuous semigroup `T_0(τ)` with `‖T_0(τ)‖ ≤ e^{-τ/4}` and any
  norm-continuous family `K(h)` (`h > 0`) of compact operators obeying `K(s + t) = T_0(s) ∘ K(t)`
  (`s ≥ 0, t > 0`) and `‖K(h)‖ ≤ C_K e^{-h/4}(e^h - 1)^{-1/2}`, the Volterra equation
  `T(τ) = T_0(τ) - ∫_0^τ K(τ - r) T(r) dr` yields a strongly continuous semigroup `T(τ)` (`τ ≥ 0`)
  with `IsCompactOperator (T 1 - T_0 1)`. -/
  volterra_compact_semigroup :
    ∀ (T0 K : ℝ → EnergySpace →L[ℝ] EnergySpace) (C_K : ℝ),
      0 < C_K →
      T0 0 = ContinuousLinearMap.id ℝ EnergySpace →
      (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → T0 (τ₁ + τ₂) = (T0 τ₁).comp (T0 τ₂)) →
      (∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T0 τ u) (Set.Ici 0)) →
      (∀ τ : ℝ, 0 ≤ τ → ‖T0 τ‖ ≤ Real.exp (-τ / 4)) →
      (∀ h : ℝ, 0 < h → IsCompactOperator (K h)) →
      ContinuousOn K (Set.Ioi 0) →
      (∀ s t : ℝ, 0 ≤ s → 0 < t → K (s + t) = (T0 s).comp (K t)) →
      (∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * Real.exp (-h / 4) * (Real.exp h - 1) ^ (-(1 : ℝ) / 2)) →
      ∃ T : ℝ → EnergySpace →L[ℝ] EnergySpace,
        T 0 = ContinuousLinearMap.id ℝ EnergySpace ∧
        (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → T (τ₁ + τ₂) = (T τ₁).comp (T τ₂)) ∧
        (∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0)) ∧
        (∀ τ : ℝ, 0 ≤ τ → ∀ u : EnergySpace,
          T τ u = T0 τ u - ∫ r in Set.Ioo (0 : ℝ) τ, K (τ - r) (T r u)) ∧
        IsCompactOperator (T 1 - T0 1)
  /-- General weak-to-mild semigroup uniqueness for ANY smooth decaying drift `U` and ANY
  strongly continuous semigroup `T(τ)` solving the linearized equation with `u_*(s, x) = s^{-1/2} U(x/√s)`
  (Ladyzhenskaya 1969; Pazy): any global `C([σ, S]; H)` weak solution `zH` on `[σ, S]` obeys
  the similarity evolution `X(s) = T(log(s / r)) X(r)` for `σ < r ≤ s ≤ S` (and from `σ > 0`). -/
  linearized_mild_uniqueness :
    ∀ (U : Space3 → Space3) (T : ℝ → EnergySpace →L[ℝ] EnergySpace),
      ContDiff ℝ ∞ U → (∃ C_U : ℝ, 0 < C_U ∧ ∀ y : Space3, ‖U y‖ ≤ C_U / (1 + ‖y‖)) →
      T 0 = ContinuousLinearMap.id ℝ EnergySpace →
      (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → T (τ₁ + τ₂) = (T τ₁).comp (T τ₂)) →
      (∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0)) →
      (∀ (u : EnergySpace) (S : ℝ), 1 < S →
        SatisfiesForcedHeatEq 1 S
          (fun s y i k =>
            outerProd ((Real.sqrt s)⁻¹ • U ((Real.sqrt s)⁻¹ • y))
              ((Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • y)) i k +
            outerProd ((Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • y))
              ((Real.sqrt s)⁻¹ • U ((Real.sqrt s)⁻¹ • y)) i k)
          (fun s x => (Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • x))) →
      ∀ (σ S : ℝ) (zH : ℝ → EnergySpace),
        0 ≤ σ → σ < S → S ≤ 1 →
        ContinuousOn zH (Set.Icc σ S) →
        SatisfiesForcedHeatEq σ S
          (fun s y i k =>
            outerProd ((Real.sqrt s)⁻¹ • U ((Real.sqrt s)⁻¹ • y)) ((zH s).1 y) i k +
            outerProd ((zH s).1 y) ((Real.sqrt s)⁻¹ • U ((Real.sqrt s)⁻¹ • y)) i k)
          (fun s y => (zH s).1 y) →
        ∃ (X : ℝ → EnergySpace),
          (∀ s ∈ Set.Icc σ S, 0 < s →
            ((X s).1 : Space3 → Space3) =ᵐ[volume]
              fun y => Real.sqrt s • (zH s).1 (Real.sqrt s • y)) ∧
          (∀ r s : ℝ, σ < r → r ≤ s → s ≤ S →
            X s = T (Real.log (s / r)) (X r)) ∧
          (0 < σ → ∀ s ∈ Set.Icc σ S,
            X s = T (Real.log (s / σ)) (X σ))
  /-- General forced-heat Duhamel recovery + backward-heat tempered-distribution uniqueness +
  harmonic Liouville theorem on `ℝ³` (Evans, Ch. 2; Ladyzhenskaya 1969):
  for any `0 ≤ σ < S ≤ 1`, `0 < d < 1`, componentwise `L²((σ, S) × ℝ³)` forcing tensor `G`,
  and local divergence-free `L²_loc` solution `z` of `∂_s z - Δz + div G + ∇p = 0` on `[σ, S]`
  with polynomial growth `‖z(s)‖_{L²(B_R)} ≤ C (1 + R^d)` and continuous solenoidal test pairings
  matching `z_init ∈ H` at `σ`, `z` agrees a.e. at every `s ∈ [σ, S]` with the mild
  `C([σ, S]; H) ∩ L²([σ, S]; H¹)` solution obeying the standard heat energy estimate. -/
  C_heat : ℝ
  C_heat_pos : 0 < C_heat
  forced_heat_liouville :
    ∀ (σ S d C_poly : ℝ) (G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ)
      (z : ℝ → Space3 → Space3) (z_init : EnergySpace),
      0 ≤ σ → σ < S → S ≤ 1 → 0 < d → d < 1 → 0 ≤ C_poly →
      (∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => G tx.1 tx.2 i k) 2
        ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3))) →
      SatisfiesForcedHeatEq σ S G z →
      (∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R →
        ∫ y in Metric.ball (0 : Space3) R, ‖z s y‖ ^ 2 ≤ (C_poly * (1 + R ^ d)) ^ 2) →
      (∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η →
        ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ (z s y) (η y)) (Set.Icc σ S) ∧
        ∫ y : Space3, inner ℝ (z σ y) (η y) = ∫ y : Space3, inner ℝ (z_init.1 y) (η y)) →
      ∃ (zH : ℝ → EnergySpace) (gradZ : ℝ → Space3 → Fin 3 → Space3),
        ContinuousOn zH (Set.Icc σ S) ∧
        zH σ = z_init ∧
        (∀ s ∈ Set.Icc σ S, ((zH s).1 : Space3 → Space3) =ᵐ[volume] z s) ∧
        (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradZ tx.1 tx.2 i) 2
          ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3))) ∧
        (∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
          ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
            ∫ y : Space3, inner ℝ (gradZ s y i) (η y) =
              -(∫ y : Space3, inner ℝ ((zH s).1 y) (partialDerivVec i η y))) ∧
        (∀ s ∈ Set.Icc σ S,
          ‖zH s‖ ^ 2 + ∫ r in Set.Ioo σ s, ∫ y : Space3, gradNormSq gradZ r y ≤
            ‖z_init‖ ^ 2 + C_heat * ∫ r in Set.Ioo σ s, ∫ y : Space3, tensorNormSq (G r y))
  /-- Standard Helmholtz--Weyl density of smooth compactly supported solenoidal fields
  `C_{c,σ}^∞(ℝ³)` in `H = L²_σ(ℝ³)` (Temam 1977, Ch. I §1.4; Galdi 2011, Thm. III.2.3):
  if `u ∈ H` is orthogonal to every `η ∈ C_{c,σ}^∞(ℝ³)`, then `u = 0`. -/
  solenoidal_tests_separate :
    ∀ u : EnergySpace,
      (∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η →
        ∫ y : Space3, inner ℝ (u.1 y) (η y) = 0) →
      u = 0
  /-- Standard Weyl's lemma + harmonic Liouville + Pettis measurability on the separable
  weighted Hilbert space `L²(ℝ³; (1 + |x|²)⁻² dx)` (Temam 1977; Evans Ch. 2; Pettis 1938):
  any family `z(s)` of weakly divergence-free `L²_loc` fields on `[σ, S]` with sublinear
  polynomial ball growth `R^d` (`0 < d < 1`) and continuous `C_{c,σ}^∞` pairings admits a
  jointly measurable space-time representative `z_meas` agreeing a.e. at every `s ∈ [σ, S]`. -/
  weyl_liouville_joint_measurable :
    ∀ (σ S d C_poly : ℝ) (z : ℝ → Space3 → Space3),
      0 ≤ σ → σ < S → 0 < d → d < 1 → 0 ≤ C_poly →
      (∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R →
        MemLp (z s) 2 (volume.restrict (Metric.ball (0 : Space3) R))) →
      (∀ s ∈ Set.Icc σ S, ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ →
        ∫ y : Space3, inner ℝ (z s y) (gradScalar φ y) = 0) →
      (∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R →
        ∫ y in Metric.ball (0 : Space3) R, ‖z s y‖ ^ 2 ≤ (C_poly * (1 + R ^ d)) ^ 2) →
      (∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η →
        ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ (z s y) (η y)) (Set.Icc σ S)) →
      ∃ z_meas : ℝ → Space3 → Space3,
        AEStronglyMeasurable (fun tx : ℝ × Space3 => z_meas tx.1 tx.2)
          ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)) ∧
        ∀ s ∈ Set.Icc σ S, z_meas s =ᵐ[volume] z s

/-- General textbook Leray (1934) mollified 3D Navier--Stokes well-posedness, Caffarelli--Kohn--
Nirenberg (1982) local/global energy extension, and Aubin--Lions / Leray--Hopf compactness
(eventual-on-each-strip formulation with parenthesized integral equicontinuity, weak gradients,
and uniform `L^{5/3}` pressure bounds). -/
structure GeneralMollifiedNSInputs where
  /-- Standard Leray (1934) well-posedness of spatially mollified 3D NS with measurable bounded
  drift `V` and componentwise `L²((ε, 1) × ℝ³)` forcing tensor `D` on `[ε, 1]`. -/
  mollified_NS_wellposed :
    ∀ (ker : MollifierKernel) (V : ℝ → Space3 → Space3) (D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ)
      (ε h : ℝ), 0 < ε → ε < 1 → 0 < h → h ≤ Real.sqrt ε →
      AEStronglyMeasurable (fun tx : ℝ × Space3 => V tx.1 tx.2)
        ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)) →
      (∃ C_V : ℝ, ∀ t ∈ Set.Icc ε 1, ∀ x : Space3, ‖V t x‖ ≤ C_V) →
      (∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => D tx.1 tx.2 i k) 2
        ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3))) →
      ∀ w0 : EnergySpace,
        ∃ (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
          IsRegularizedSolution ker V D w0 ε h w gradW p
  /-- Standard Leray (1934) global continuation of pure mollified 3D NS (`V = 0, D = 0`) on
  `[T_0, ∞)` from any `H` datum, with weak spatial gradient, `L²` pressure on finite strips,
  distributional equation, global energy dissipation, and local energy identity. -/
  pure_mollified_NS_global :
    ∀ (ker : MollifierKernel) (T0 h : ℝ), 0 < T0 → 0 < h →
      ∀ u0 : EnergySpace,
        ∃ (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
          u T0 = u0 ∧
          ContinuousOn u (Set.Ici T0) ∧
          (∀ T : ℝ, T0 < T → ∀ i : Fin 3,
            MemLp (fun tx : ℝ × Space3 => gradU tx.1 tx.2 i) 2
              ((volume.restrict (Set.Ioo T0 T)).prod (volume : Measure Space3))) ∧
          (∀ᵐ t ∂(volume.restrict (Set.Ioi T0)),
            ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
              ∫ x : Space3, inner ℝ (gradU t x i) (η x) =
                -(∫ x : Space3, inner ℝ ((u t).1 x) (partialDerivVec i η x))) ∧
          (∀ T : ℝ, T0 < T →
            MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2
              ((volume.restrict (Set.Ioo T0 T)).prod (volume : Measure Space3))) ∧
          (∀ t : ℝ, T0 ≤ t →
            ‖u t‖ ^ 2 + 2 * ∫ q in Set.Ioo T0 t, ∫ x : Space3, gradNormSq gradU q x ≤ ‖u0‖ ^ 2) ∧
          (∀ η : ℝ × Space3 → Space3,
            ContDiff ℝ ∞ η → HasCompactSupport η →
            tsupport η ⊆ Set.Ioi T0 ×ˢ (Set.univ : Set Space3) →
            ∫ t in Set.Ioi T0, ∫ x : Space3,
              (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
                - ∑ i : Fin 3, ∑ k : Fin 3,
                    outerProd ((u t).1 x) (mollify ker h (u t).1 x) i k *
                      partialDerivScalar k (fun y => η (t, y) i) x
                - p t x * divVec (fun y => η (t, y)) x) = 0) ∧
          (∀ φ : ℝ × Space3 → ℝ,
            ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ Set.Ioi T0 ×ˢ (Set.univ : Set Space3) →
            ∫ t in Set.Ioi T0, ∫ x : Space3,
              (-(1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 *
                  (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
                + gradNormSq gradU t x * φ (t, x)
                - ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 + p t x) *
                    inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)) =
              ∫ t in Set.Ioi T0, ∫ x : Space3,
                (1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 *
                  inner ℝ (mollify ker h (u t).1 x - (u t).1 x)
                    (gradScalar (fun y => φ (t, y)) x))
  /-- Standard Caffarelli--Kohn--Nirenberg (1982) / Aubin--Lions / Leray--Hopf compactness
  theorem on `(0, ∞) × ℝ³` (eventual-on-each-strip form so sequences starting at `ε_k ↓ 0`
  apply directly on every positive strip `[δ, T]` for `k ≥ K0`, with properly parenthesized
  equicontinuous compact test pairings). -/
  leray_hopf_compactness :
    ∀ (u_seq : ℕ → ℝ → EnergySpace) (grad_seq : ℕ → ℝ → Space3 → Fin 3 → Space3)
      (p_seq : ℕ → ℝ → Space3 → ℝ),
      (∀ (δ T : ℝ), 0 < δ → δ < T →
        ∃ K0 : ℕ,
          (∀ k ≥ K0, ∀ φ : EnergySpace,
            ContinuousOn (fun t : ℝ => inner ℝ (u_seq k t) φ) (Set.Icc δ T)) ∧
          (∀ k ≥ K0, ∀ᵐ t ∂(volume.restrict (Set.Ioo δ T)),
            ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
              ∫ x : Space3, inner ℝ (grad_seq k t x i) (η x) =
                -(∫ x : Space3, inner ℝ ((u_seq k t).1 x) (partialDerivVec i η x))) ∧
          (∃ M_T : ℝ, ∀ k ≥ K0, ∀ t ∈ Set.Icc δ T, ‖u_seq k t‖ ≤ M_T) ∧
          (∃ G_T : ℝ, ∀ k ≥ K0, ∀ i : Fin 3,
            MemLp (fun tx : ℝ × Space3 => grad_seq k tx.1 tx.2 i) 2
              ((volume.restrict (Set.Ioo δ T)).prod (volume : Measure Space3)) ∧
            ∫ tx in (Set.Ioo δ T ×ˢ (Set.univ : Set Space3)),
              ‖grad_seq k tx.1 tx.2 i‖ ^ 2 ≤ G_T) ∧
          (∃ P_T : ℝ, ∀ k ≥ K0,
            MemLp (fun tx : ℝ × Space3 => p_seq k tx.1 tx.2) ((5 : ℝ≥0∞) / 3)
              ((volume.restrict (Set.Ioo δ T)).prod (volume : Measure Space3)) ∧
            ∫ tx in (Set.Ioo δ T ×ˢ (Set.univ : Set Space3)),
              |p_seq k tx.1 tx.2| ^ ((5 : ℝ) / 3) ≤ P_T) ∧
          (∀ η : Space3 → Space3, IsSmoothCompactVec η →
            ∀ ε_eq : ℝ, 0 < ε_eq → ∃ ρ_eq : ℝ, 0 < ρ_eq ∧
              ∀ k ≥ K0, ∀ s ∈ Set.Icc δ T, ∀ t ∈ Set.Icc δ T, |s - t| < ρ_eq →
                |(∫ x : Space3, inner ℝ ((u_seq k s).1 x) (η x)) -
                 (∫ x : Space3, inner ℝ ((u_seq k t).1 x) (η x))| < ε_eq)) →
      (∀ T : ℝ, 0 < T →
        ∃ (M0 G0 P0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < T →
          ∃ K0 : ℕ, ∀ k ≥ K0,
            (∀ t ∈ Set.Icc δ T, ‖u_seq k t‖ ≤ M0) ∧
            (∀ i : Fin 3,
              ∫ tx in (Set.Ioo δ T ×ˢ (Set.univ : Set Space3)),
                ‖grad_seq k tx.1 tx.2 i‖ ^ 2 ≤ G0) ∧
            (∫ tx in (Set.Ioo δ T ×ˢ (Set.univ : Set Space3)),
              |p_seq k tx.1 tx.2| ^ ((5 : ℝ) / 3) ≤ P0)) →
      (∀ η : ℝ × Space3 → Space3,
        ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3) →
        Filter.Tendsto (fun k =>
          ∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3,
            (-inner ℝ ((u_seq k t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
              - ∑ i : Fin 3, ∑ m : Fin 3,
                  outerProd ((u_seq k t).1 x) ((u_seq k t).1 x) i m *
                    partialDerivScalar m (fun y => η (t, y) i) x
              - p_seq k t x * divVec (fun y => η (t, y)) x))
          Filter.atTop (nhds 0)) →
      (∀ φ : ℝ × Space3 → ℝ,
        ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3) →
        (∀ t : ℝ, 0 < t → ∀ x : Space3, 0 ≤ φ (t, x)) →
        ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ k ≥ N,
          ∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3,
            (-(1 / 2 : ℝ) * ‖(u_seq k t).1 x‖ ^ 2 *
                (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
              + gradNormSq (grad_seq k) t x * φ (t, x)
              - ((1 / 2 : ℝ) * ‖(u_seq k t).1 x‖ ^ 2 + p_seq k t x) *
                  inner ℝ ((u_seq k t).1 x) (gradScalar (fun y => φ (t, y)) x)) ≤ δ) →
      ∃ (sub : ℕ → ℕ), StrictMono sub ∧
        ∃ (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
          (∀ t : ℝ, 0 < t → ∀ φ : EnergySpace,
            Filter.Tendsto (fun k => inner ℝ (u_seq (sub k) t) φ)
              Filter.atTop (nhds (inner ℝ (u t) φ))) ∧
          (∀ φ : EnergySpace, ContinuousOn (fun t : ℝ => inner ℝ (u t) φ) (Set.Ioi 0)) ∧
          (∀ T : ℝ, 0 < T → ∃ M_T : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, ‖u t‖ ≤ M_T) ∧
          (∀ T : ℝ, 0 < T → ∀ i : Fin 3,
            MemLp (fun tx : ℝ × Space3 => gradU tx.1 tx.2 i) 2 (SpaceTimeMeasure T)) ∧
          IsWeakSpatialGrad u gradU ∧
          (∀ T : ℝ, 0 < T →
            MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) ((5 : ℝ≥0∞) / 3) (SpaceTimeMeasure T)) ∧
          SatisfiesDistributionalNS u p ∧
          SatisfiesLocalEnergyInequalityPos u gradU p
  /-- Standard Caffarelli--Kohn--Nirenberg (1982) / Leray energy extension down to `t = 0`:
  any weakly continuous distributional NS solution in `L^∞_t H ∩ L²_t H¹` obeying
  `SatisfiesLocalEnergyInequalityPos`, `MemLp p (5/3)`, and strong initial attainment
  `u(t) → u_in` in `H` obeys the full global and local energy inequalities down to `t = 0`. -/
  energy_extension_to_zero :
    ∀ (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3)
      (p : ℝ → Space3 → ℝ) (u_in : EnergySpace),
      (∀ φ : EnergySpace, ContinuousOn (fun t : ℝ => inner ℝ (u t) φ) (Set.Ioi 0)) →
      Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds u_in) →
      (∀ T : ℝ, 0 < T → ∃ M_T : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, ‖u t‖ ≤ M_T) →
      (∀ T : ℝ, 0 < T → ∀ i : Fin 3,
        MemLp (fun tx : ℝ × Space3 => gradU tx.1 tx.2 i) 2 (SpaceTimeMeasure T)) →
      IsWeakSpatialGrad u gradU →
      (∀ T : ℝ, 0 < T →
        MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) ((5 : ℝ≥0∞) / 3) (SpaceTimeMeasure T)) →
      SatisfiesDistributionalNS u p →
      SatisfiesLocalEnergyInequalityPos u gradU p →
      SatisfiesGlobalEnergyInequality u gradU u_in ∧
      SatisfiesLocalEnergyInequality u gradU p u_in
  /-- Standard Leray (1934) uniqueness and continuous dependence on the initial datum `w0 ∈ H`
  in `C([ε, 1]; H)` and `L²((ε, 1) × ℝ³)` for `∇w`, for the spatially mollified equation (8)
  with measurable bounded drift `V` and `L²` forcing tensor `D` (Ladyzhenskaya 1969, Ch. VI). -/
  mollified_NS_unique_and_cont_dep :
    ∀ (ker : MollifierKernel) (V : ℝ → Space3 → Space3) (D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ)
      (ε h : ℝ), 0 < ε → ε < 1 → 0 < h → h ≤ Real.sqrt ε →
      AEStronglyMeasurable (fun tx : ℝ × Space3 => V tx.1 tx.2)
        ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)) →
      (∃ C_V : ℝ, ∀ t ∈ Set.Icc ε 1, ∀ x : Space3, ‖V t x‖ ≤ C_V) →
      (∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => D tx.1 tx.2 i k) 2
        ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3))) →
      (∀ (w0 : EnergySpace) (w₁ w₂ : ℝ → EnergySpace)
        (g₁ g₂ : ℝ → Space3 → Fin 3 → Space3) (p₁ p₂ : ℝ → Space3 → ℝ),
        IsRegularizedSolution ker V D w0 ε h w₁ g₁ p₁ →
        IsRegularizedSolution ker V D w0 ε h w₂ g₂ p₂ →
        (∀ t ∈ Set.Icc ε 1, w₁ t = w₂ t) ∧
        (∀ᵐ tx ∂((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)),
          g₁ tx.1 tx.2 = g₂ tx.1 tx.2)) ∧
      (∀ (w0_seq : ℕ → EnergySpace) (w0 : EnergySpace)
        (w_seq : ℕ → ℝ → EnergySpace) (w : ℝ → EnergySpace)
        (g_seq : ℕ → ℝ → Space3 → Fin 3 → Space3) (g : ℝ → Space3 → Fin 3 → Space3)
        (p_seq : ℕ → ℝ → Space3 → ℝ) (p : ℝ → Space3 → ℝ),
        Filter.Tendsto w0_seq Filter.atTop (nhds w0) →
        (∀ n, IsRegularizedSolution ker V D (w0_seq n) ε h (w_seq n) (g_seq n) (p_seq n)) →
        IsRegularizedSolution ker V D w0 ε h w g p →
        (∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc ε 1, ‖w_seq n t - w t‖ < δ) ∧
        Filter.Tendsto (fun n => ∫ t in Set.Ioo ε 1, ∫ x : Space3,
            ∑ i : Fin 3, ‖g_seq n t x i - g t x i‖ ^ 2)
          Filter.atTop (nhds 0))
  /-- Standard Calderón--Zygmund double Riesz pressure operator `ℛ(F) = (-Δ)⁻¹ ∂_i ∂_k F_{ik}`
  on `ℝ³` with `L²`, `L^{5/3}`, and far-field `|y|⁻³` kernel bounds (Stein, *Singular Integrals*,
  Ch. II; Caffarelli--Kohn--Nirenberg 1982), plus identification of the `L²` pressure of
  mollified Navier--Stokes solutions with `ℛ(flux)`. -/
  rieszPressure : (Space3 → Fin 3 → Fin 3 → ℝ) → (Space3 → ℝ)
  C_CZ2 : ℝ
  C_CZ2_pos : 0 < C_CZ2
  C_CZ53 : ℝ
  C_CZ53_pos : 0 < C_CZ53
  C_CZ_far : ℝ
  C_CZ_far_pos : 0 < C_CZ_far
  rieszPressure_L2 :
    ∀ F : Space3 → Fin 3 → Fin 3 → ℝ,
      (∀ i k : Fin 3, MemLp (fun x : Space3 => F x i k) 2 (volume : Measure Space3)) →
      MemLp (rieszPressure F) 2 (volume : Measure Space3) ∧
      ∫ x : Space3, (rieszPressure F x) ^ 2 ≤ C_CZ2 * ∫ x : Space3, tensorNormSq (F x)
  rieszPressure_L53 :
    ∀ F : Space3 → Fin 3 → Fin 3 → ℝ,
      (∀ i k : Fin 3, MemLp (fun x : Space3 => F x i k) ((5 : ℝ≥0∞) / 3) (volume : Measure Space3)) →
      MemLp (rieszPressure F) ((5 : ℝ≥0∞) / 3) (volume : Measure Space3) ∧
      ∫ x : Space3, |rieszPressure F x| ^ ((5 : ℝ) / 3) ≤
        C_CZ53 * ∫ x : Space3, (tensorNormSq (F x)) ^ ((5 : ℝ) / 6)
  rieszPressure_far :
    ∀ (R : ℝ) (F : Space3 → Fin 3 → Fin 3 → ℝ),
      0 < R →
      (∀ i k : Fin 3, MemLp (fun x : Space3 => F x i k) ((5 : ℝ≥0∞) / 3) (volume : Measure Space3)) →
      (∀ x ∈ Metric.ball (0 : Space3) (2 * R), ∀ i k : Fin 3, F x i k = 0) →
      IntegrableOn (fun y : Space3 => ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (F y)))
        (Metric.ball (0 : Space3) (2 * R))ᶜ →
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Space3) R)),
        |rieszPressure F x| ≤
          C_CZ_far * ∫ y in (Metric.ball (0 : Space3) (2 * R))ᶜ,
            ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (F y))
  rieszPressure_add :
    ∀ F₁ F₂ : Space3 → Fin 3 → Fin 3 → ℝ,
      (∀ i k : Fin 3, MemLp (fun x : Space3 => F₁ x i k) 2 volume ∨
        MemLp (fun x : Space3 => F₁ x i k) ((5 : ℝ≥0∞) / 3) volume) →
      (∀ i k : Fin 3, MemLp (fun x : Space3 => F₂ x i k) 2 volume ∨
        MemLp (fun x : Space3 => F₂ x i k) ((5 : ℝ≥0∞) / 3) volume) →
      rieszPressure (fun x i k => F₁ x i k + F₂ x i k) =ᵐ[volume]
        fun x => rieszPressure F₁ x + rieszPressure F₂ x
  rieszPressure_smul :
    ∀ (c0 : ℝ) (F : Space3 → Fin 3 → Fin 3 → ℝ),
      (∀ i k : Fin 3, MemLp (fun x : Space3 => F x i k) 2 volume ∨
        MemLp (fun x : Space3 => F x i k) ((5 : ℝ≥0∞) / 3) volume) →
      rieszPressure (fun x i k => c0 * F x i k) =ᵐ[volume] fun x => c0 * rieszPressure F x
  rieszPressure_weak_L2 :
    ∀ (F_seq : ℕ → ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (F : ℝ → Space3 → Fin 3 → Fin 3 → ℝ)
      (a b : ℝ), a < b →
      (∀ n i k, MemLp (fun tx : ℝ × Space3 => F_seq n tx.1 tx.2 i k) 2
        ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3))) →
      (∀ i k, MemLp (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) 2
        ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3))) →
      (∀ (i k : Fin 3) (φ : ℝ × Space3 → ℝ),
        MemLp φ 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) →
        Filter.Tendsto (fun n => ∫ t in Set.Ioo a b, ∫ x : Space3, F_seq n t x i k * φ (t, x))
          Filter.atTop (nhds (∫ t in Set.Ioo a b, ∫ x : Space3, F t x i k * φ (t, x)))) →
      ∀ φ : ℝ × Space3 → ℝ,
        MemLp φ 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) →
        Filter.Tendsto (fun n => ∫ t in Set.Ioo a b, ∫ x : Space3,
            rieszPressure (F_seq n t) x * φ (t, x))
          Filter.atTop (nhds (∫ t in Set.Ioo a b, ∫ x : Space3,
            rieszPressure (F t) x * φ (t, x)))
  pressure_eq_riesz :
    ∀ (a b : ℝ) (u : ℝ → EnergySpace) (F : ℝ → Space3 → Fin 3 → Fin 3 → ℝ)
      (p : ℝ → Space3 → ℝ), a < b →
      (∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) 2
        ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3))) →
      MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2
        ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) →
      (∀ η : ℝ × Space3 → Space3,
        ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ Set.Ioo a b ×ˢ (Set.univ : Set Space3) →
        ∫ t in Set.Ioo a b, ∫ x : Space3,
          (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3,
                F t x i k * partialDerivScalar k (fun y => η (t, y) i) x
            - p t x * divVec (fun y => η (t, y)) x) = 0) →
      ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), p t =ᵐ[volume] rieszPressure (F t)
  /-- Standard parabolic local energy identity for `C([a, b]; H) ∩ L²([a, b]; H¹)` weak
  solutions of `∂_t u - Δu + div(u ⊗ B + F) + ∇p = 0` with bounded weakly solenoidal drift `B`,
  `F ∈ L²`, and `p ∈ L²` (Ladyzhenskaya 1969, Ch. III §2; Lions 1969; CKN 1982). -/
  parabolic_local_energy_identity :
    ∀ (a b : ℝ) (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3)
      (B : ℝ → Space3 → Space3) (F : ℝ → Space3 → Fin 3 → Fin 3 → ℝ)
      (p : ℝ → Space3 → ℝ), a < b →
      ContinuousOn u (Set.Icc a b) →
      (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradU tx.1 tx.2 i) 2
        ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3))) →
      (∀ᵐ t ∂(volume.restrict (Set.Ioo a b)),
        ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
          ∫ x : Space3, inner ℝ (gradU t x i) (η x) =
            -(∫ x : Space3, inner ℝ ((u t).1 x) (partialDerivVec i η x))) →
      AEStronglyMeasurable (fun tx : ℝ × Space3 => B tx.1 tx.2)
        ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) →
      (∃ C_B : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : Space3, ‖B t x‖ ≤ C_B) →
      (∀ t ∈ Set.Icc a b, ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ →
        ∫ x : Space3, inner ℝ (B t x) (gradScalar φ x) = 0) →
      (∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) 2
        ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3))) →
      MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2
        ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) →
      (∀ η : ℝ × Space3 → Space3,
        ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ Set.Ioo a b ×ˢ (Set.univ : Set Space3) →
        ∫ t in Set.Ioo a b, ∫ x : Space3,
          (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3,
                (outerProd ((u t).1 x) (B t x) i k + F t x i k) *
                  partialDerivScalar k (fun y => η (t, y) i) x
            - p t x * divVec (fun y => η (t, y)) x) = 0) →
      ∀ φ : ℝ × Space3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∀ s ∈ Set.Icc a b,
          ((1 / 2 : ℝ) * ∫ x : Space3, φ (s, x) * ‖(u s).1 x‖ ^ 2) +
            (∫ t in Set.Ioo a s, ∫ x : Space3, φ (t, x) * gradNormSq gradU t x) =
          ((1 / 2 : ℝ) * ∫ x : Space3, φ (a, x) * ‖(u a).1 x‖ ^ 2) +
            (∫ t in Set.Ioo a s, ∫ x : Space3,
              ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 *
                  (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x
                    + inner ℝ (B t x) (gradScalar (fun y => φ (t, y)) x))
                + ∑ i : Fin 3, ∑ k : Fin 3,
                    F t x i k * (φ (t, x) * (gradU t x k) i +
                      ((u t).1 x i) * partialDerivScalar k (fun y => φ (t, y)) x)
                + p t x * inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)))
  /-- Standard 3D Gagliardo--Nirenberg--Sobolev interpolation `L^∞_t L²_x ∩ L²_t H¹_x ↪ L^{10/3}_{t,x}`
  both locally on balls `B_R` and globally on `ℝ³` (Ladyzhenskaya 1959; Nirenberg 1959; CKN 1982). -/
  C_GN : ℝ
  C_GN_pos : 0 < C_GN
  gagliardo_nirenberg_3d_ball :
    ∀ (a b R E0 G0 : ℝ) (u : ℝ → Space3 → Space3) (gradU : ℝ → Space3 → Fin 3 → Space3),
      a < b → 0 < R → 0 ≤ E0 → 0 ≤ G0 →
      AEStronglyMeasurable (fun tx : ℝ × Space3 => u tx.1 tx.2)
        ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Metric.ball (0 : Space3) R))) →
      (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradU tx.1 tx.2 i) 2
        ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Metric.ball (0 : Space3) R)))) →
      (∀ᵐ t ∂(volume.restrict (Set.Ioo a b)),
        ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
          tsupport η ⊆ Metric.ball (0 : Space3) R →
          ∫ x : Space3, inner ℝ (gradU t x i) (η x) =
            -(∫ x : Space3, inner ℝ (u t x) (partialDerivVec i η x))) →
      (∀ t ∈ Set.Ioo a b, MemLp (u t) 2 (volume.restrict (Metric.ball (0 : Space3) R)) ∧
        ∫ x in Metric.ball (0 : Space3) R, ‖u t x‖ ^ 2 ≤ E0) →
      (∫ t in Set.Ioo a b, ∫ x in Metric.ball (0 : Space3) R, gradNormSq gradU t x ≤ G0) →
      MemLp (fun tx : ℝ × Space3 => u tx.1 tx.2) ((10 : ℝ≥0∞) / 3)
        ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Metric.ball (0 : Space3) R))) ∧
      ∫ t in Set.Ioo a b, ∫ x in Metric.ball (0 : Space3) R, ‖u t x‖ ^ ((10 : ℝ) / 3) ≤
        C_GN * E0 ^ ((2 : ℝ) / 3) * (G0 + R ^ (-(2 : ℝ)) * (b - a) * E0)
  gagliardo_nirenberg_3d_global :
    ∀ (a b E0 G0 : ℝ) (u : ℝ → EnergySpace) (u_rep : ℝ → Space3 → Space3)
      (gradU : ℝ → Space3 → Fin 3 → Space3),
      a < b → 0 ≤ E0 → 0 ≤ G0 →
      ContinuousOn u (Set.Icc a b) →
      AEStronglyMeasurable (fun tx : ℝ × Space3 => u_rep tx.1 tx.2)
        ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) →
      (∀ t ∈ Set.Icc a b, u_rep t =ᵐ[volume] (u t).1) →
      (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradU tx.1 tx.2 i) 2
        ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3))) →
      (∀ᵐ t ∂(volume.restrict (Set.Ioo a b)),
        ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
          ∫ x : Space3, inner ℝ (gradU t x i) (η x) =
            -(∫ x : Space3, inner ℝ ((u t).1 x) (partialDerivVec i η x))) →
      (∀ t ∈ Set.Ioo a b, ‖u t‖ ^ 2 ≤ E0) →
      (∫ t in Set.Ioo a b, ∫ x : Space3, gradNormSq gradU t x ≤ G0) →
      MemLp (fun tx : ℝ × Space3 => u_rep tx.1 tx.2) ((10 : ℝ≥0∞) / 3)
        ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) ∧
      ∫ t in Set.Ioo a b, ∫ x : Space3, ‖u_rep t x‖ ^ ((10 : ℝ) / 3) ≤
        C_GN * E0 ^ ((2 : ℝ) / 3) * G0
  /-- Standard local Aubin--Lions / Rellich--Kondrachov compactness on `[0, 1] × ℝ³` for a
  sequence of local `L^∞_s L²(B_R) ∩ L²_s H¹(B_R)` fields on varying subintervals
  `[σ_j, S_j] ⊆ [0, 1]` with `σ_j → σ`, `S_j → S` and equicontinuous smooth compact test
  pairings (Aubin 1963; Lions 1969; Simon 1987). -/
  local_aubin_lions_compactness :
    ∀ (σ_seq S_seq : ℕ → ℝ) (σ S : ℝ)
      (z_seq : ℕ → ℝ → Space3 → Space3) (g_seq : ℕ → ℝ → Space3 → Fin 3 → Space3),
      (∀ j, 0 ≤ σ_seq j ∧ σ_seq j ≤ S_seq j ∧ S_seq j ≤ 1) →
      Filter.Tendsto σ_seq Filter.atTop (nhds σ) →
      Filter.Tendsto S_seq Filter.atTop (nhds S) →
      (∀ j R, 0 < R →
        AEStronglyMeasurable (fun tx : ℝ × Space3 => z_seq j tx.1 tx.2)
          ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume.restrict (Metric.ball (0 : Space3) R))) ∧
        (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => g_seq j tx.1 tx.2 i) 2
          ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume.restrict (Metric.ball (0 : Space3) R))))) →
      (∀ j, ∀ᵐ s ∂(volume.restrict (Set.Ioo (σ_seq j) (S_seq j))),
        ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
          ∫ y : Space3, inner ℝ (g_seq j s y i) (η y) =
            -(∫ y : Space3, inner ℝ (z_seq j s y) (partialDerivVec i η y))) →
      (∀ R : ℝ, 0 < R → ∃ M_R : ℝ, ∀ j,
        (∀ s ∈ Set.Icc (σ_seq j) (S_seq j),
          MemLp (z_seq j s) 2 (volume.restrict (Metric.ball (0 : Space3) R)) ∧
          ∫ y in Metric.ball (0 : Space3) R, ‖z_seq j s y‖ ^ 2 ≤ M_R) ∧
        ∫ s in Set.Ioo (σ_seq j) (S_seq j),
          ∫ y in Metric.ball (0 : Space3) R, gradNormSq (g_seq j) s y ≤ M_R) →
      (∀ η : Space3 → Space3, IsSmoothCompactVec η →
        (∀ j, ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ (z_seq j s y) (η y))
          (Set.Icc (σ_seq j) (S_seq j))) ∧
        ∀ ε_eq : ℝ, 0 < ε_eq → ∃ ρ_eq : ℝ, 0 < ρ_eq ∧
          ∀ j, ∀ s ∈ Set.Icc (σ_seq j) (S_seq j), ∀ t ∈ Set.Icc (σ_seq j) (S_seq j),
            |s - t| < ρ_eq →
              |(∫ y : Space3, inner ℝ (z_seq j s y) (η y)) -
               (∫ y : Space3, inner ℝ (z_seq j t y) (η y))| < ε_eq) →
      ∃ (sub : ℕ → ℕ), StrictMono sub ∧
        ∃ (z : ℝ → Space3 → Space3) (gradZ : ℝ → Space3 → Fin 3 → Space3),
          (∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R →
            MemLp (z s) 2 (volume.restrict (Metric.ball (0 : Space3) R))) ∧
          (∀ R : ℝ, 0 < R →
            MemLp (fun tx : ℝ × Space3 => z tx.1 tx.2) 2
              ((volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R)))) ∧
          (∀ R : ℝ, 0 < R → ∀ i : Fin 3,
            MemLp (fun tx : ℝ × Space3 => gradZ tx.1 tx.2 i) 2
              ((volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R)))) ∧
          (∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
            ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
              ∫ y : Space3, inner ℝ (gradZ s y i) (η y) =
                -(∫ y : Space3, inner ℝ (z s y) (partialDerivVec i η y))) ∧
          (∀ η : Space3 → Space3, IsSmoothCompactVec η →
            ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ (z s y) (η y)) (Set.Icc σ S) ∧
            ∀ (s_seq : ℕ → ℝ) (s : ℝ),
              (∀ j, s_seq j ∈ Set.Icc (σ_seq (sub j)) (S_seq (sub j))) →
              Filter.Tendsto s_seq Filter.atTop (nhds s) →
              Filter.Tendsto (fun j => ∫ y : Space3, inner ℝ (z_seq (sub j) (s_seq j) y) (η y))
                Filter.atTop (nhds (∫ y : Space3, inner ℝ (z s y) (η y)))) ∧
          (∀ R : ℝ, 0 < R →
            Filter.Tendsto (fun j =>
              ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
                ‖(if s ∈ Set.Icc (σ_seq (sub j)) (S_seq (sub j)) then z_seq (sub j) s y else 0) -
                 (if s ∈ Set.Icc σ S then z s y else 0)‖ ^ 2)
              Filter.atTop (nhds 0)) ∧
          (∀ (R : ℝ), 0 < R → ∀ (i : Fin 3) (φ : ℝ × Space3 → Space3),
            MemLp φ 2 ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
              (volume.restrict (Metric.ball (0 : Space3) R))) →
            Filter.Tendsto (fun j =>
              ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
                inner ℝ
                  (if s ∈ Set.Ioo (σ_seq (sub j)) (S_seq (sub j)) then g_seq (sub j) s y i else 0)
                  (φ (s, y)))
              Filter.atTop (nhds (∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
                inner ℝ (if s ∈ Set.Ioo σ S then gradZ s y i else 0) (φ (s, y)))))

end NavierStokesPrevalence
