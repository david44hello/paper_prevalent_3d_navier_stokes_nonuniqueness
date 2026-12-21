-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.EnergySpace
public import NavierStokesPrevalence.Defs.NavierStokes
public import NavierStokesPrevalence.Defs.CitedCIJP
public import NavierStokesPrevalence.Defs.TextbookInputs
import NavierStokesPrevalence.Proofs.Section2Curl
import NavierStokesPrevalence.Proofs.Section2Cutoff
import NavierStokesPrevalence.Proofs.Section3Spectral
import NavierStokesPrevalence.Proofs.Section3Lemma31Full
import NavierStokesPrevalence.Proofs.Section4PartA
import NavierStokesPrevalence.Proofs.Section4PartB
import NavierStokesPrevalence.Proofs.Section5Prop51
import NavierStokesPrevalence.Proofs.Section6StrongTrace
import NavierStokesPrevalence.Proofs.LebesgueDiff
import NavierStokesPrevalence.Proofs.Section6Switched
import NavierStokesPrevalence.Proofs.HaarNullPrevalence
import NavierStokesPrevalence.Proofs.MultiCenterDim

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! ## Section 2: Localized Singular Field and Uniform Defect Bound -/

/-- Section 2 vector calculus identity: for any smooth off-zero, divergence-free,
homogeneous degree `-1` field `U_0` on `ℝ³ \ {0}`, `∇ × (U_0 × x) = 2 U_0 + (x · ∇) U_0 = U_0`. -/
theorem sec2_curl_cross_eq_self
    (U0 : Space3 → Space3)
    (hSmooth : ContDiffOn ℝ ∞ U0 ({(0 : Space3)}ᶜ))
    (hDiv : ∀ x : Space3, x ≠ 0 → divVec U0 x = 0)
    (hHom : ∀ t : ℝ, 0 < t → ∀ x : Space3, x ≠ 0 → U0 (t • x) = t⁻¹ • U0 x) :
    ∀ x : Space3, x ≠ 0 → curlVec (fun y => cross3 (U0 y) y) x = U0 x := by
  exact sec2_curl_cross_eq_self_proof U0 hSmooth hDiv hHom

/-- Section 2 cutoff localization and uniform `L²` defect bound:
for every `η > 0`, there exist a smooth cutoff `θ` (`SmoothRadialCutoff`, smooth with values `0`
on `‖x‖ ≤ 1/2` and `1` on `‖x‖ ≥ 1`), scale `ρ > 0`, and localized field `ψ ∈ H` with
representative `localizedField c.U0 (θ.dilate ρ)` smooth off `0`, compactly supported inside the
open ball `B_η(0)`, matching the homogeneous degree `-1` core `c.U0` (nonzero somewhere off `0`)
near `0`, and having `‖ψ‖₂ < η`; moreover `V_b(t) → ψ` in `L²(ℝ³)` as `t ↓ 0` and the concrete
Section 2 defect tensor `defectTensor c (θ.dilate ρ) b t` is componentwise `L²` and uniformly
bounded on `(0, 1]` for all `|b| ≤ 1`. -/
theorem sec2_localized_field_and_defect
    (c : CIJPProfileData) :
    ∀ η : ℝ, 0 < η →
      ∃ (θ : SmoothRadialCutoff) (ρ : ℝ) (ψ : EnergySpace),
        0 < ρ ∧
        SmoothOffOriginCoreSupportedIn ψ c.U0 η ∧
        ((ψ.1 : Space3 → Space3) =ᵐ[volume] localizedField c.U0 (θ.dilate ρ)) ∧
        ‖ψ‖ < η ∧
        (∀ b : ℝ, |b| ≤ 1 →
          (∀ t : ℝ, 0 < t →
            MemLp (fun x : Space3 => approxProfile c (θ.dilate ρ) b t x - (ψ.1 : Space3 → Space3) x)
              2 (volume : Measure Space3)) ∧
          Filter.Tendsto
            (fun t : ℝ => ∫ x : Space3, ‖approxProfile c (θ.dilate ρ) b t x - (ψ.1 : Space3 → Space3) x‖ ^ 2)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
        (∃ C_D : ℝ, 0 < C_D ∧
          ∀ b : ℝ, |b| ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
            (∀ i k : Fin 3,
              MemLp (fun x : Space3 => defectTensor c (θ.dilate ρ) b t x i k)
                2 (volume : Measure Space3)) ∧
            ∫ x : Space3, tensorNormSq (defectTensor c (θ.dilate ρ) b t x) ≤ C_D) := by
  exact sec2_localized_field_and_defect_proof c

/-! ## Section 3: Spectral Split Application, Expanding Norm, and Lemma 3.1 -/

/-- Section 3.1 spectral split application: from `CIJPProfileData` and the general analytic
Fredholm / Riesz spectral theory (`GeneralHeatAndFredholmInputs`), there exist a spectral-gap
exponent `a ∈ (λ, 1/4)` and a full `SpectralSplitAt c a` on the actual linearized semigroup
around `c.U` (including `H¹` regularity of `F`, compact-test projection `P` and Riesz projection
`Q` with separate roles, exact integral Lyapunov norm equivalence, `2(f, A f)_* = ‖f‖₂²`,
nonincrease under `e^{-τ A}` for `τ ≥ 0`, and exact dyadic annular sum). -/
theorem sec3_spectral_split_and_lyapunov
    (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs) :
    ∃ (a : ℝ) (_ha1 : c.lam < a) (_ha2 : a < (1 : ℝ) / 4) (sp : SpectralSplitAt c a),
      let d := (1 : ℝ) / 2 + 2 * a
      (0 < d ∧ d < 1 ∧ 0 < 1 - 4 * a ∧ (1 : ℝ) / 2 < (3 : ℝ) / 2 - d) ∧
      (∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧
        ∀ f : sp.F, c1 * ‖f‖ ≤ sp.lyapNorm f ∧ sp.lyapNorm f ≤ c2 * ‖f‖) ∧
      (∀ f : sp.F, 2 * sp.lyapInner f (sp.A f) = ‖f‖ ^ 2) ∧
      (∀ τ : ℝ, 0 ≤ τ → ∀ f : sp.F,
        sp.lyapNorm (NormedSpace.exp ((-τ) • sp.A) f) ≤ sp.lyapNorm f) ∧
      (∀ s : ℝ, 0 < s →
        ∑' k : ℕ, ((2 : ℝ) ^ k * Real.sqrt s) ^ (2 * d - 2) =
          s ^ (d - 1) / (1 - (2 : ℝ) ^ (4 * a - 1))) := by
  exact sec3_spectral_split_and_lyapunov_proof c hf

/-- Lemma 3.1 (Recovery from local bounds on the actual linearized equation (4)):
for `0 ≤ σ < S ≤ 1` and any local weak solution `z` of Eq. (4) obeying the local `L²(B_R)`
growth bound (Eq. (6)) and weak initial trace `initF`, there is a recovered global evolution
`zH, ZH` on `[σ, S]` with `Z(s) ∈ F`, `P Z(s) = Z(s)` (compact-test projection `P`), and
`s ∂_s P Z(s) = (L - a I) P Z(s)` at every positive time `s ∈ [σ, S]` (`0 < s`, including
one-sided endpoint derivatives), genuine space-time `L²` weak spatial gradient `gradZ`, and
global energy/dissipation bounds (Eq. (7)) `≤ C_F S^d |P Z(S)|_*²` with `C_F` independent of the
growth bound `C_grow`. -/
theorem lemma_3_1
    (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs)
    (a : ℝ) (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4) (sp : SpectralSplitAt c a) :
    ∃ C_F : ℝ, 0 < C_F ∧
      ∀ (σ S C_grow : ℝ), 0 ≤ σ → σ < S → S ≤ 1 → 0 ≤ C_grow →
        ∀ (z : ℝ → Space3 → Space3) (initF : Option sp.F),
          SatisfiesLinearizedEq c σ S z →
          HasLinearGrowthBound a σ S C_grow z →
          HasLinearInitialTrace sp σ S z initF →
          ∃ (zH ZH : ℝ → EnergySpace) (gradZ : ℝ → Space3 → Fin 3 → Space3),
            (∀ s ∈ Set.Icc σ S, ((zH s).1 : Space3 → Space3) =ᵐ[volume] z s) ∧
            (σ = 0 → zH 0 = 0) ∧
            (∀ f : sp.F, initF = some f → 0 < σ →
              ((zH σ).1 : Space3 → Space3) =ᵐ[volume]
                fun y => σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f).1 ((Real.sqrt σ)⁻¹ • y)) ∧
            (∀ s ∈ Set.Icc σ S, 0 < s →
              ((ZH s).1 : Space3 → Space3) =ᵐ[volume]
                fun y => s ^ ((1 : ℝ) / 2 - a) • z s (Real.sqrt s • y)) ∧
            (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradZ tx.1 tx.2 i) 2
              ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3))) ∧
            (∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
              ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
                ∫ y : Space3, inner ℝ (gradZ s y i) (η y) =
                  -(∫ y : Space3, inner ℝ ((zH s).1 y) (partialDerivVec i η y))) ∧
            (∀ s ∈ Set.Icc σ S, 0 < s → ZH s ∈ sp.subspace) ∧
            (∀ s ∈ Set.Icc σ S, 0 < s → sp.embed (sp.P (ZH s).1) = ZH s) ∧
            (∀ s ∈ Set.Icc σ S, 0 < s →
              HasDerivWithinAt (fun q : ℝ => sp.P (ZH q).1)
                (s⁻¹ • sp.A (sp.P (ZH s).1)) (Set.Icc σ S) s) ∧
            (∀ s ∈ Set.Icc σ S,
              ‖zH s‖ ^ 2 ≤
                C_F * S ^ ((1 : ℝ) / 2 + 2 * a) * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2) ∧
            (∫ s in Set.Ioo σ S, ∫ y : Space3, gradNormSq gradZ s y ≤
              C_F * S ^ ((1 : ℝ) / 2 + 2 * a) * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2) := by
  exact lemma_3_1_proof c hf a ha1 ha2 sp

/-! ## Section 4: Compactness at the Initial Time (Lemma 4.1) -/

/-- Lemma 4.1 (Compactness and strictness of the concrete centered energy (Eq. (10)) on actual
solutions of Eq. (8), for `m ≥ 1` separated centers):
(a) for sufficiently large `M` and sufficiently small `t`, whenever both bootstrap bounds
(`supCenteredEnergy ≤ M²` and `lyapNorm (rescaledProjCoord) ≤ 1`) hold at every center across
`[ε, t]`, the centered energy bound is strict at `t`, uniformly in `(b, ε, h, f)` with `|f_k|_* ≤ 2`;
(b) along any sequence obeying both bootstrap bounds on `[ε_j, t_j]` with fixed `M` and `t_j ↓ 0`,
a common subsequence gives an existing time derivative `d_j` on `[ε_j, 1]` (including the right
derivative at `t_j = ε_j`) such that `P Y_j(t_j) → v` and `t_j d_j → (L - a I) v` for some `v ∈ F`. -/
theorem lemma_4_1
    (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs)
    (ns : GeneralMollifiedNSInputs)
    (a : ℝ) (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4) (sp : SpectralSplitAt c a)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (g : EnergySpace)
    (hg : ∀ i : Fin m, CenteredBound g (cfg.centers i)) :
    (∃ M_min : ℝ, 0 < M_min ∧
      ∀ M : ℝ, M_min ≤ M →
        ∃ T_str : ℝ, 0 < T_str ∧ T_str < 1 ∧
          ∀ (b : Fin m → Set.Icc (-1 : ℝ) 1) (ε h t : ℝ) (f : Fin m → sp.F)
            (w0 : EnergySpace) (w : ℝ → EnergySpace)
            (gradW : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
            0 < ε → ε ≤ t → t ≤ T_str → 0 < h → h ≤ Real.sqrt ε →
            (∀ k : Fin m, sp.lyapNorm (f k) ≤ 2) →
            ((w0.1 : Space3 → Space3) =ᵐ[volume] fun x =>
              mollify ker ε g.1 x +
                ∑ k : Fin m, ε ^ (a - (1 / 2 : ℝ)) • (sp.embed (f k)).1 ((Real.sqrt ε)⁻¹ • (x - cfg.centers k))) →
            IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
              w0 ε h w gradW p →
            (∀ k : Fin m, ∀ q ∈ Set.Icc ε t,
              supCenteredEnergy w gradW (cfg.centers k) a ε q ≤ M ^ 2 ∧
              sp.lyapNorm (rescaledProjCoord sp w (cfg.centers k) q) ≤ 1) →
            ∀ k : Fin m, supCenteredEnergy w gradW (cfg.centers k) a ε t < M ^ 2) ∧
    (∀ (M : ℝ), 0 < M →
      ∀ (b : ℕ → Fin m → Set.Icc (-1 : ℝ) 1) (ε h t : ℕ → ℝ) (f : ℕ → Fin m → sp.F)
        (w0 : ℕ → EnergySpace) (w : ℕ → ℝ → EnergySpace)
        (gradW : ℕ → ℝ → Space3 → Fin 3 → Space3) (p : ℕ → ℝ → Space3 → ℝ)
        (i : Fin m),
        (∀ j, 0 < ε j ∧ ε j ≤ t j ∧ t j ≤ 1 ∧ 0 < h j ∧ h j ≤ Real.sqrt (ε j)) →
        Filter.Tendsto t Filter.atTop (nhds 0) →
        (∀ j, ∀ k : Fin m, sp.lyapNorm (f j k) ≤ 2) →
        (∀ j, ((w0 j).1 : Space3 → Space3) =ᵐ[volume] fun x =>
          mollify ker (ε j) g.1 x +
            ∑ k : Fin m, (ε j) ^ (a - (1 / 2 : ℝ)) •
              (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k))) →
        (∀ j, IsRegularizedSolution ker (multiApproxProfile c θ cfg (b j))
          (multiDefectTensor c θ cfg (b j)) (w0 j) (ε j) (h j) (w j) (gradW j) (p j)) →
        (∀ j, ∀ k : Fin m, ∀ q ∈ Set.Icc (ε j) (t j),
          supCenteredEnergy (w j) (gradW j) (cfg.centers k) a (ε j) q ≤ M ^ 2 ∧
          sp.lyapNorm (rescaledProjCoord sp (w j) (cfg.centers k) q) ≤ 1) →
        ∃ (φ : ℕ → ℕ), StrictMono φ ∧
          ∃ (v : sp.F) (d_seq : ℕ → sp.F),
            (∀ j : ℕ, HasDerivWithinAt
              (fun q => rescaledProjCoord sp (w (φ j)) (cfg.centers i) q)
              (d_seq j) (Set.Icc (ε (φ j)) 1) (t (φ j))) ∧
            Filter.Tendsto
              (fun j => rescaledProjCoord sp (w (φ j)) (cfg.centers i) (t (φ j)))
              Filter.atTop (nhds v) ∧
            Filter.Tendsto
              (fun j => t (φ j) • d_seq j)
              Filter.atTop (nhds (sp.A v))) := by
  exact ⟨lemma_4_1_partA c hf ns a ha1 ha2 sp θ ker cfg g hg,
    lemma_4_1_partB_proof c hf ns a ha1 ha2 sp θ ker cfg g hg⟩

/-! ## Section 5: Choosing the Initial Correction (Proposition 5.1) -/

/-- Proposition 5.1 (Finite-dimensional shooting on the actual regularized equation (8)):
for `g` obeying (2) at each center `x_i`, there exist uniform `M > 0` and `T ∈ (0, 1)` chosen
BEFORE `b`, `ε`, and `h` such that for every `b ∈ [-1, 1]^m`, `0 < ε < T`, and `0 < h ≤ √ε`,
one can choose `f ∈ F^m` with `|f_k|_* ≤ 2` so that the regularized solution `w` satisfies both
bootstrap bounds on `[ε, T]`. Handles both `F = {0}` and `F ≠ {0}`. -/
theorem proposition_5_1
    (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs)
    (ns : GeneralMollifiedNSInputs) (brouwer : BrouwerNoRetraction)
    (a : ℝ) (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4) (sp : SpectralSplitAt c a)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (g : EnergySpace)
    (hg : ∀ i : Fin m, CenteredBound g (cfg.centers i)) :
    ∃ (M T : ℝ), 0 < M ∧ 0 < T ∧ T < 1 ∧
      ∀ (b : Fin m → Set.Icc (-1 : ℝ) 1) (ε h : ℝ),
        0 < ε → ε < T → 0 < h → h ≤ Real.sqrt ε →
        ∃ (f : Fin m → sp.F) (w0 : EnergySpace) (w : ℝ → EnergySpace)
          (gradW : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
          (∀ k : Fin m, sp.lyapNorm (f k) ≤ 2) ∧
          ((w0.1 : Space3 → Space3) =ᵐ[volume] fun x =>
            mollify ker ε g.1 x +
              ∑ k : Fin m, ε ^ (a - (1 / 2 : ℝ)) • (sp.embed (f k)).1 ((Real.sqrt ε)⁻¹ • (x - cfg.centers k))) ∧
          IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
            w0 ε h w gradW p ∧
          (∀ k : Fin m, ∀ t ∈ Set.Icc ε T,
            supCenteredEnergy w gradW (cfg.centers k) a ε t ≤ M ^ 2 ∧
            sp.lyapNorm (rescaledProjCoord sp w (cfg.centers k) t) ≤ 1) := by
  have h41 := lemma_4_1 c hf ns a ha1 ha2 sp θ ker cfg g hg
  exact proposition_5_1_from_lemma_4_1 c hf ns brouwer a ha1 ha2 sp θ ker cfg g hg h41.1 h41.2

/-! ## Section 6: Switched Limit, Strong Attainment, Lebesgue Differentiation, and Theorem 1.1 -/

/-- Section 6 strong initial attainment: for `d > 0` and `T0 > 0`, weak convergence
`u(q) - V(q) ⇀ g` in `H` plus the sharp upper norm bound `‖u(q) - V(q)‖² ≤ ‖g‖² + C (M² q^d + q)`
on `(0, T0]` and `V(q) → ψ` in `H` imply strong convergence `u(q) → g + ψ` in `H` as `q ↓ 0`. -/
theorem sec6_strong_initial_trace
    (u V : ℝ → EnergySpace) (g ψ : EnergySpace) (C M d T0 : ℝ)
    (hd : 0 < d) (hT0 : 0 < T0)
    (hWeak : ∀ φ : EnergySpace,
      Filter.Tendsto (fun q : ℝ => inner ℝ (u q - V q) φ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (inner ℝ g φ)))
    (hSharp : ∀ q : ℝ, 0 < q → q ≤ T0 →
      ‖u q - V q‖ ^ 2 ≤ ‖g‖ ^ 2 + C * (M ^ 2 * q ^ d + q))
    (hV : Filter.Tendsto V (nhdsWithin 0 (Set.Ioi 0)) (nhds ψ)) :
    Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds (g + ψ)) := by
  exact sec6_strong_initial_trace_proof u V g ψ C M d T0 hd hT0 hWeak hSharp hV

/-- Section 6 Lebesgue differentiation step: every finite-energy divergence-free field `g ∈ H`
obeys the centered bound (Eq. (2)) at Lebesgue-almost every `x ∈ ℝ³`. -/
theorem sec6_ae_centered_bound (g : EnergySpace) :
    ∀ᵐ x : Space3, CenteredBound g x := by
  exact sec6_ae_centered_bound_proof g

/-- Section 6 & 7 switched-approximation application theorem:
from `Proposition 5.1`, defect cancellation, vanishing of the error in Eq. (15) away from `0`,
Leray--Hopf compactness, strong attainment via `sec6_strong_initial_trace`, and weak lower
semicontinuity, for any `m` separated centers where `g` obeys (2), there exist uniform `M, T_0`
such that every `b ∈ [-1, 1]^m` yields a global suitable Leray--Hopf solution from `g + ∑ ψ_i`
satisfying the centered remainder bound `‖u_b(t) - V_b(t)‖_{L²(B_{R√t}(x_i))} ≤ M R^d t^{a + 1/4}`
for all `R ≥ 1` and `0 < t ≤ T_0`. -/
theorem sec6_switched_limit_to_suitable_LH
    (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs)
    (ns : GeneralMollifiedNSInputs) (brouwer : BrouwerNoRetraction)
    (a : ℝ) (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4) (sp : SpectralSplitAt c a)
    (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (psiAt : Fin m → EnergySpace)
    (hpsi : ∀ i : Fin m, ((psiAt i).1 : Space3 → Space3) =ᵐ[volume]
      fun x => localizedField c.U0 (θ.dilate (cfg.radii i)) (x - cfg.centers i))
    (g : EnergySpace) (hg : ∀ i : Fin m, CenteredBound g (cfg.centers i)) :
    ∃ (M T0 : ℝ), 0 < M ∧ 0 < T0 ∧ T0 < 1 ∧
      ∀ b : Fin m → Set.Icc (-1 : ℝ) 1,
        ∃ (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
          IsGlobalSuitableLerayHopfSolution u gradU p (g + ∑ i : Fin m, psiAt i) ∧
          (∀ i : Fin m, ∀ R : ℝ, 1 ≤ R → ∀ t : ℝ, 0 < t → t ≤ T0 →
            ∫ y in Metric.ball (cfg.centers i) (R * Real.sqrt t),
              ‖(u t).1 y - multiApproxProfile c θ cfg b t y‖ ^ 2 ≤
                (M * R ^ ((1 : ℝ) / 2 + 2 * a) * t ^ (a + (1 : ℝ) / 4)) ^ 2) := by
  exact sec6_switched_limit_from_prop_5_1 c hf ns brouwer a ha1 ha2 sp θ cfg psiAt hpsi g hg
    (fun ker => proposition_5_1 c hf ns brouwer a ha1 ha2 sp θ ker cfg g hg)

/-- Theorem 1.1(a): For each `η > 0`, there is one `ψ ∈ H`, smooth away from the origin with
topological support in the open ball `B_η(0)`, matching the nonzero degree `-1` core `c.U0`
near `0`, and `‖ψ‖₂ < η`, such that for every `g ∈ H` and every `x ∈ ℝ³` obeying Eq. (2),
`g + τ_x ψ` admits a continuum of global suitable Leray--Hopf solutions pairwise distinct on
every initial interval `(0, T)`. -/
theorem theorem_1_1a
    (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs)
    (ns : GeneralMollifiedNSInputs) (brouwer : BrouwerNoRetraction) :
    ∀ η : ℝ, 0 < η →
      ∃ ψ : EnergySpace,
        SmoothOffOriginCoreSupportedIn ψ c.U0 η ∧
        ‖ψ‖ < η ∧
        ∀ (g : EnergySpace) (x : Space3),
          CenteredBound g x → HasContinuumSolutions (g + tauH x ψ) := by
  exact LaneA.theorem_1_1a_of_bridges c
    (fun η hη => by
      rcases sec2_localized_field_and_defect c η hη with ⟨θ, ρ, ψ, hρ, hsupp, hae, hnorm, _, _⟩
      exact ⟨θ, ρ, ψ, hρ, hsupp, hae, hnorm⟩)
    (by
      rcases sec3_spectral_split_and_lyapunov c hf with ⟨a, ha1, ha2, sp, _⟩
      exact ⟨a, ha1, ha2, ⟨sp⟩⟩)
    (fun a ha1 ha2 sp θ _ cfg psiAt hpsi g hg =>
      sec6_switched_limit_to_suitable_LH c hf ns brouwer a ha1 ha2 sp θ cfg psiAt hpsi g hg)

/-- Theorem 1.1(b): For the same localized field `ψ ∈ H` (fixed before `g`), every `g ∈ H`
admits a continuum of global suitable Leray--Hopf solutions for `g + τ_x ψ`, pairwise distinct
on every `(0, T)`, at Lebesgue-almost every center `x ∈ ℝ³`. -/
theorem theorem_1_1b
    (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs)
    (ns : GeneralMollifiedNSInputs) (brouwer : BrouwerNoRetraction) :
    ∀ η : ℝ, 0 < η →
      ∃ ψ : EnergySpace,
        SmoothOffOriginCoreSupportedIn ψ c.U0 η ∧
        ‖ψ‖ < η ∧
        (∀ (g : EnergySpace) (x : Space3),
          CenteredBound g x → HasContinuumSolutions (g + tauH x ψ)) ∧
        (∀ g : EnergySpace, ∀ᵐ x : Space3, HasContinuumSolutions (g + tauH x ψ)) := by
  exact LaneA.theorem_1_1b_of_1a c (theorem_1_1a c hf ns brouwer)

/-- Theorem 1.1(c): For the same localized field `ψ ∈ H`, the set of initial velocities without
continuum immediate branching is Haar null in `H`, explicitly witnessed by the compactly
supported translation measure `translationCubeMeasure ψ`; in particular, the set
`{ v | HasUniqueSolution v }` of data admitting at most one global suitable Leray--Hopf velocity
for positive times is Haar null in `H` (uniqueness among all Leray--Hopf velocities implies
`HasUniqueSolution`, so its subset inherits Haar nullity). -/
theorem theorem_1_1c
    (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs)
    (ns : GeneralMollifiedNSInputs) (brouwer : BrouwerNoRetraction) :
    ∀ η : ℝ, 0 < η →
      ∃ ψ : EnergySpace,
        SmoothOffOriginCoreSupportedIn ψ c.U0 η ∧
        ‖ψ‖ < η ∧
        (∀ (g : EnergySpace) (x : Space3),
          CenteredBound g x → HasContinuumSolutions (g + tauH x ψ)) ∧
        (∀ g : EnergySpace, ∀ᵐ x : Space3, HasContinuumSolutions (g + tauH x ψ)) ∧
        IsHaarNullWitnessed { v : EnergySpace | ¬ HasContinuumSolutions v }
          (translationCubeMeasure ψ) ∧
        IsHaarNull { v : EnergySpace | HasUniqueSolution v } := by
  exact LaneA.theorem_1_1c_of_1a c (theorem_1_1a c hf ns brouwer)

/-- Theorem 1.1(d): Initial velocities admitting immediate branching (a continuum of global
suitable Leray--Hopf solutions pairwise distinct on every `(0, T)`) are dense in `H`. -/
theorem theorem_1_1d
    (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs)
    (ns : GeneralMollifiedNSInputs) (brouwer : BrouwerNoRetraction) :
    Dense { v : EnergySpace | HasContinuumSolutions v } := by
  exact LaneA.theorem_1_1d_of_1b c (theorem_1_1b c hf ns brouwer)

/-! ## Section 7: Independent Local Parameters and Infinite Hausdorff Dimension (Corollary 7.1) -/

/-- Section 7 quantitative parameter family, space-time `L²` Holder separation, and finite-dimensional
Hausdorff dimension lower bound: for `m ≥ 1` separated centers where `g` obeys (2), there is a
`[-1, 1]^m`-indexed family inside `SolutionSetOn T (g + ∑ ψ_i)` obeying the quantitative
separation estimate `‖u_b - u_{b'}‖_{L²((0,T)×ℝ³)} ≥ c'_T Δ_b^{(a + 3/4) / (a - λ)}` for all
`0 < Δ_b ≤ 2`, yielding `dimH (S_T(g + ∑ ψ_i)) ≥ m α` with common `m`-independent exponent
`α = (a - λ) / (a + 3/4) > 0`. -/
theorem sec7_holder_and_dimH_lower_bound
    (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs)
    (ns : GeneralMollifiedNSInputs) (brouwer : BrouwerNoRetraction)
    (a : ℝ) (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4) (sp : SpectralSplitAt c a)
    (θ : SmoothRadialCutoff) {m : ℕ} (hm : 1 ≤ m) (cfg : SeparatedCenters m)
    (psiAt : Fin m → EnergySpace)
    (hpsi : ∀ i : Fin m, ((psiAt i).1 : Space3 → Space3) =ᵐ[volume]
      fun x => localizedField c.U0 (θ.dilate (cfg.radii i)) (x - cfg.centers i))
    (g : EnergySpace) (hg : ∀ i : Fin m, CenteredBound g (cfg.centers i)) :
    ∀ T : ℝ, 0 < T →
      (∃ (u_fam : (Fin m → Set.Icc (-1 : ℝ) 1) → SpaceTimeL2 T) (c_T : ℝ),
        0 < c_T ∧
        (∀ b, u_fam b ∈ SolutionSetOn T (g + ∑ i : Fin m, psiAt i)) ∧
        (∀ b b' : Fin m → Set.Icc (-1 : ℝ) 1,
          c_T * (dist (fun i : Fin m => (b i).1) (fun i : Fin m => (b' i).1)) ^
              ((a + (3 : ℝ) / 4) / (a - c.lam)) ≤
            ‖u_fam b - u_fam b'‖)) ∧
      (m : ℝ≥0∞) * ENNReal.ofReal ((a - c.lam) / (a + (3 : ℝ) / 4)) ≤
        dimH (SolutionSetOn T (g + ∑ i : Fin m, psiAt i)) := by
  rcases sec6_switched_limit_to_suitable_LH c hf ns brouwer a ha1 ha2 sp θ cfg psiAt hpsi g hg with
    ⟨M, T0, hM, hT0, hT01, hsols⟩
  exact LaneA.sec7_holder_and_dimH_lower_bound_of_bridges c ha1 ha2 θ hm cfg psiAt g hM hT0 hT01 hsols

/-- Corollary 7.1 (Infinite Hausdorff dimension for prevalent initial data):
for every `η > 0`, there is a single field `Ψ ∈ H` with essential support strictly inside `B_η(0)`
and `‖Ψ‖₂ < η` whose compactly supported translation probability measure `translationCubeMeasure Ψ`
witnesses that for prevalent `v ∈ H`, the solution set `S_T(v)` has infinite Hausdorff dimension
in the space-time `L²((0, T) × ℝ³)` metric for every `0 < T < ∞`. -/
theorem corollary_7_1
    (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs)
    (ns : GeneralMollifiedNSInputs) (brouwer : BrouwerNoRetraction) :
    ∀ η : ℝ, 0 < η →
      ∃ Ψ : EnergySpace,
        HasSupportStrictlyInBall Ψ η ∧
        ‖Ψ‖ < η ∧
        IsPrevalentWitnessed { v : EnergySpace | HasInfiniteDimSolutions v }
          (translationCubeMeasure Ψ) := by
  exact LaneA.corollary_7_1_of_bridges c
    (fun η hη => by
      rcases sec2_localized_field_and_defect c η hη with ⟨θ, ρ, ψ, hρ, hsupp, hae, hnorm, _, _⟩
      exact ⟨θ, ρ, ψ, hρ, hsupp, hae, hnorm⟩)
    (by
      rcases sec3_spectral_split_and_lyapunov c hf with ⟨a, ha1, ha2, sp, _⟩
      exact ⟨a, ha1, ha2, ⟨sp⟩⟩)
    (fun a ha1 ha2 sp θ _ hm cfg psiAt hpsi g hg T hT =>
      (sec7_holder_and_dimH_lower_bound c hf ns brouwer a ha1 ha2 sp θ hm cfg psiAt hpsi g hg T hT).2)

end NavierStokesPrevalence
