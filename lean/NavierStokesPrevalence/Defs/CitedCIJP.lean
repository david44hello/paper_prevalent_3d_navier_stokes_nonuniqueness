-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.EnergySpace
public import NavierStokesPrevalence.Defs.NavierStokes

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff
open MeasureTheory Filter Topology

/-! ## Cited Input: Cadiot--Ionescu--Jia--Palasek (CIJP) Self-Similar Profile and Unstable Mode -/

/-- Spatial divergence `(div B)_i(x) = ∑_k ∂_k B_{ik}(x)` of a 3×3 tensor field `B`. -/
noncomputable def divTensor (B : Space3 → Fin 3 → Fin 3 → ℝ) (x : Space3) : Space3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i =>
    ∑ k : Fin 3, partialDerivScalar k (fun y => B y i k) x

/-- Cited self-similar profile and unstable linear mode from
Cadiot--Ionescu--Jia--Palasek (2026), Proposition 1.2, Lemma 2.10, and (2.89)--(2.91).

Note: `U` and `U0` are pointwise fields `ℝ³ → ℝ³` with nonzero degree `-1` far-field decay
and are therefore NOT globally in `L²(ℝ³)`; only `U - U0`, `Φ`, and the localized field
`ψ = U0 - W` belong to `L²(ℝ³)`. -/
structure CIJPProfileData where
  /-- Smooth solenoidal self-similar Navier--Stokes profile `U : ℝ³ → ℝ³`. -/
  U : Space3 → Space3
  /-- Smooth solenoidal unstable linear eigenfunction `Φ : ℝ³ → ℝ³`. -/
  Phi : Space3 → Space3
  /-- Smooth off-zero solenoidal homogeneous degree `-1` leading field `U_0 : ℝ³ → ℝ³`. -/
  U0 : Space3 → Space3
  /-- Associated smooth pressure for `u_*` and linearized pressure for `X_1`. -/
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
  /-- `U_0` is smooth off the origin, nonzero away from the origin, divergence-free off the origin,
  and homogeneous of degree `-1`. -/
  U0_smooth_off_zero : ContDiffOn ℝ ∞ U0 ({(0 : Space3)}ᶜ)
  U0_nonzero : ∃ x : Space3, x ≠ 0 ∧ U0 x ≠ 0
  U0_div_free_off_zero : ∀ x : Space3, x ≠ 0 → divVec U0 x = 0
  U0_homog_neg_one : ∀ t : ℝ, 0 < t → ∀ x : Space3, x ≠ 0 → U0 (t • x) = t⁻¹ • U0 x
  /-- Pointwise bound `|U_0(x)| ≤ C_0 / |x|` on `ℝ³ \ {0}`. -/
  U0_bound : ∃ C0 : ℝ, 0 < C0 ∧ ∀ x : Space3, x ≠ 0 → ‖U0 x‖ ≤ C0 * ‖x‖⁻¹
  /-- Self-similar Navier--Stokes equation (CIJP (2.91)):
  `u_*(t, x) = t^{-1/2} U(x / √t)` solves unforced 3D NS for `t > 0` with pressure `t^{-1} PStar(x / √t)`. -/
  uStar_solves_NS : ∀ t : ℝ, 0 < t → ∀ x : Space3,
    deriv (fun s => (Real.sqrt s)⁻¹ • U ((Real.sqrt s)⁻¹ • x)) t
      - laplacianVec (fun y => (Real.sqrt t)⁻¹ • U ((Real.sqrt t)⁻¹ • y)) x
      + divTensor (fun y =>
          outerProd ((Real.sqrt t)⁻¹ • U ((Real.sqrt t)⁻¹ • y))
            ((Real.sqrt t)⁻¹ • U ((Real.sqrt t)⁻¹ • y))) x
      + gradScalar (fun y => t⁻¹ * PStar ((Real.sqrt t)⁻¹ • y)) x = 0
  /-- Linearized Navier--Stokes equation at `u_*` (CIJP (2.91)):
  `X_1(t, x) = t^{λ - 1/2} Φ(x / √t)` solves the linearization for `t > 0`. -/
  XMode_solves_linear : ∀ t : ℝ, 0 < t → ∀ x : Space3,
    deriv (fun s => s ^ (lam - (1 / 2 : ℝ)) • Phi ((Real.sqrt s)⁻¹ • x)) t
      - laplacianVec (fun y => t ^ (lam - (1 / 2 : ℝ)) • Phi ((Real.sqrt t)⁻¹ • y)) x
      + divTensor (fun y => fun i k =>
          outerProd ((Real.sqrt t)⁻¹ • U ((Real.sqrt t)⁻¹ • y))
            (t ^ (lam - (1 / 2 : ℝ)) • Phi ((Real.sqrt t)⁻¹ • y)) i k +
          outerProd (t ^ (lam - (1 / 2 : ℝ)) • Phi ((Real.sqrt t)⁻¹ • y))
            ((Real.sqrt t)⁻¹ • U ((Real.sqrt t)⁻¹ • y)) i k) x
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
  U0_weak_div_free : ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ →
    ∫ x : Space3, inner ℝ (U0 x) (gradScalar φ x) = 0

/-- Self-similar Navier--Stokes solution `u_*(t, x) = t⁻¹/² U(x / √t)` for `t > 0`. -/
noncomputable def uStar (c : CIJPProfileData) (t : ℝ) (x : Space3) : Space3 :=
  (Real.sqrt t)⁻¹ • c.U ((Real.sqrt t)⁻¹ • x)

/-- Unstable linear mode `X_b(t, x) = b t^{λ - 1/2} Φ(x / √t)` for `t > 0`. -/
noncomputable def XMode (c : CIJPProfileData) (b t : ℝ) (x : Space3) : Space3 :=
  (b * t ^ (c.lam - (1 / 2 : ℝ))) • c.Phi ((Real.sqrt t)⁻¹ • x)

/-- Cutoff solenoidal tail `W_θ(x) = ∇ × (θ(x) (U_0(x) × x))`.
Note: `W_θ` equals `U_0` outside `B_ρ`, so `W_θ` is NOT in `L²(ℝ³)`, while `∇W_θ ∈ L²(ℝ³)`. -/
noncomputable def cutoffTail (U0 : Space3 → Space3) (θ : Space3 → ℝ) (x : Space3) : Space3 :=
  curlVec (fun y => θ y • cross3 (U0 y) y) x

/-- Localized initial field `ψ_θ(x) = U_0(x) - W_θ(x)` (Section 2). -/
noncomputable def localizedField (U0 : Space3 → Space3) (θ : Space3 → ℝ) (x : Space3) : Space3 :=
  U0 x - cutoffTail U0 θ x

/-- Approximate profile `V_b(t, x) = u_*(t, x) + X_b(t, x) - W_θ(x)` (Section 2). -/
noncomputable def approxProfile (c : CIJPProfileData) (θ : Space3 → ℝ) (b t : ℝ) (x : Space3) :
    Space3 :=
  uStar c t x + XMode c b t x - cutoffTail c.U0 θ x

/-- Exact Section 2 defect tensor:
`D = ∇W + X_b ⊗ X_b - (u_* + X_b) ⊗ W - W ⊗ (u_* + X_b) + W ⊗ W`. -/
noncomputable def defectTensor (c : CIJPProfileData) (θ : Space3 → ℝ) (b t : ℝ) (x : Space3)
    (i k : Fin 3) : ℝ :=
  let W := cutoffTail c.U0 θ
  let uX := fun y => uStar c t y + XMode c b t y
  partialDerivScalar k (fun y => W y i) x
    + outerProd (XMode c b t x) (XMode c b t x) i k
    - outerProd (uX x) (W x) i k
    - outerProd (W x) (uX x) i k
    + outerProd (W x) (W x) i k

/-- Squared Frobenius norm `|B|² = ∑_{i, k} B_{ik}²` of a 3×3 tensor. -/
def tensorNormSq (B : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ k : Fin 3, (B i k) ^ 2

end NavierStokesPrevalence
