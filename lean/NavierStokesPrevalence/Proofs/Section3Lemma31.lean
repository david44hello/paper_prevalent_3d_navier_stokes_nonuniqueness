-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Analysis.Profile
public import NavierStokesPrevalence.Proofs.Section3Lyapunov
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff
open MeasureTheory Filter Topology

/-! ## Section 3: Compact-Test Projection Identity, Slow-Mode Elimination, and Fast-Subspace ODE -/

lemma integrable_inner_smooth_compact (u : L2Field) {η : Space3 → Space3}
    (hη : IsSmoothCompactVec η) :
    Integrable (fun y : Space3 => inner ℝ (u y) (η y)) := by
  have hmem : MemLp η 2 (volume : Measure Space3) :=
    (hη.1.continuous).memLp_of_hasCompactSupport hη.2
  have hL2 : Integrable (fun y : Space3 => inner ℝ (u y) ((hmem.toLp η) y)) :=
    L2.integrable_inner u (hmem.toLp η)
  refine hL2.congr ?_
  filter_upwards [hmem.coeFn_toLp] with y hy
  rw [hy]

/-- The compact-test projection `P` is the identity on `F`: `P (embed f) = f` for all `f ∈ F`.
Note: `P` is defined purely by pairings with smooth compactly supported solenoidal tests and plays
a separate role from the Riesz spectral projection `Q` (both vanish when `F = {0}`). -/
theorem compactTestProj_apply_embed
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {embed : F →ₗᵢ[ℝ] EnergySpace}
    (proj : CompactTestProjection F embed) (f : F) :
    proj.apply ((embed f).1 : Space3 → Space3) = f := by
  have hmem : f ∈ Submodule.span ℝ (Set.range proj.basis) := by
    rw [proj.span_eq_top]; trivial
  refine Submodule.span_induction (p := fun x _ => proj.apply ((embed x).1 : Space3 → Space3) = x)
    ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨l, rfl⟩
    unfold CompactTestProjection.apply
    simp_rw [proj.dual_pairing]
    simp
  · unfold CompactTestProjection.apply
    have h0 : ∀ k : Fin proj.dim,
        ∫ y : Space3, inner ℝ (((embed 0).1 : Space3 → Space3) y) (proj.tests k y) = 0 := by
      intro k
      have hae : (fun y : Space3 => inner ℝ (((embed 0).1 : Space3 → Space3) y) (proj.tests k y)) =ᵐ[volume]
          (fun _ : Space3 => (0 : ℝ)) := by
        filter_upwards [Lp.coeFn_zero Space3 2 (volume : Measure Space3)] with y hy
        have hzero : (embed 0).1 = (0 : L2Field) := by simp
        rw [hzero, hy, Pi.zero_apply, inner_zero_left]
      rw [integral_congr_ae hae, integral_zero]
    simp
  · intro x y _ _ hx hy
    unfold CompactTestProjection.apply at hx hy ⊢
    have hadd : ∀ k : Fin proj.dim,
        ∫ z : Space3, inner ℝ (((embed (x + y)).1 : Space3 → Space3) z) (proj.tests k z) =
          (∫ z : Space3, inner ℝ (((embed x).1 : Space3 → Space3) z) (proj.tests k z)) +
          (∫ z : Space3, inner ℝ (((embed y).1 : Space3 → Space3) z) (proj.tests k z)) := by
      intro k
      have hmap : (embed (x + y)).1 = (embed x).1 + (embed y).1 := by simp
      have hae :
          (fun z : Space3 => inner ℝ (((embed (x + y)).1 : Space3 → Space3) z) (proj.tests k z)) =ᵐ[volume]
            (fun z : Space3 =>
              inner ℝ (((embed x).1 : Space3 → Space3) z) (proj.tests k z) +
              inner ℝ (((embed y).1 : Space3 → Space3) z) (proj.tests k z)) := by
        rw [hmap]
        filter_upwards [Lp.coeFn_add (embed x).1 (embed y).1] with z hz
        rw [hz, Pi.add_apply, inner_add_left]
      rw [integral_congr_ae hae,
        integral_add (integrable_inner_smooth_compact (embed x).1 (proj.tests_solenoidal k).1)
          (integrable_inner_smooth_compact (embed y).1 (proj.tests_solenoidal k).1)]
    simp_rw [hadd, add_smul, Finset.sum_add_distrib]
    rw [hx, hy]
  · intro r x _ hx
    unfold CompactTestProjection.apply at hx ⊢
    have hsmul : ∀ k : Fin proj.dim,
        ∫ z : Space3, inner ℝ (((embed (r • x)).1 : Space3 → Space3) z) (proj.tests k z) =
          r * ∫ z : Space3, inner ℝ (((embed x).1 : Space3 → Space3) z) (proj.tests k z) := by
      intro k
      have hmap : (embed (r • x)).1 = r • (embed x).1 := by simp
      have hae :
          (fun z : Space3 => inner ℝ (((embed (r • x)).1 : Space3 → Space3) z) (proj.tests k z)) =ᵐ[volume]
            (fun z : Space3 =>
              r * inner ℝ (((embed x).1 : Space3 → Space3) z) (proj.tests k z)) := by
        rw [hmap]
        filter_upwards [Lp.coeFn_smul r (embed x).1] with z hz
        rw [hz, Pi.smul_apply, real_inner_smul_left]
      rw [integral_congr_ae hae, integral_const_mul]
    simp_rw [hsmul, mul_smul, ← Finset.smul_sum]
    rw [hx]

/-- Slow-mode elimination (Section 3, Lemma 3.1 for `σ = 0`):
if `X(s) = T(log(s / r)) X(r)` for `0 < r ≤ s` and `‖X(r)‖ ≤ C_X r^a`, then
`‖(I - Q) X(s)‖ ≤ C_slow C_X s^a e^{-δ_0 n}` for all `n ∈ ℕ`, so `X(s) = embed (Q (X s))`. -/
theorem slow_mode_elimination
    {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    {s C_X : ℝ} (hs : 0 < s) (_hCX : 0 ≤ C_X)
    (X : ℝ → EnergySpace)
    (hprop : ∀ r : ℝ, 0 < r → r ≤ s → X s = sp.T (Real.log (s / r)) (X r))
    (hbd : ∀ r : ℝ, 0 < r → r ≤ s → ‖X r‖ ≤ C_X * r ^ a) :
    X s = sp.embed (sp.Q (X s)) := by
  have hle_n : ∀ n : ℕ,
      ‖X s - sp.embed (sp.Q (X s))‖ ≤
        (sp.C_slow * C_X * s ^ a) * Real.exp (-sp.delta0 * (n : ℝ)) := by
    intro n
    let r := s * Real.exp (-(n : ℝ))
    have hr_pos : 0 < r := mul_pos hs (Real.exp_pos _)
    have hr_le : r ≤ s := by
      have hexp_le : Real.exp (-(n : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
      calc r = s * Real.exp (-(n : ℝ)) := rfl
        _ ≤ s * 1 := mul_le_mul_of_nonneg_left hexp_le hs.le
        _ = s := mul_one s
    have hlog : Real.log (s / r) = (n : ℝ) := by
      have hdiv : s / r = Real.exp (n : ℝ) := by
        dsimp [r]
        rw [div_eq_iff hr_pos.ne']
        calc s = s * (Real.exp (n : ℝ) * Real.exp (-(n : ℝ))) := by
              rw [← Real.exp_add]; simp
          _ = Real.exp (n : ℝ) * (s * Real.exp (-(n : ℝ))) := by ring
      rw [hdiv, Real.log_exp]
    have hXs : X s = sp.T (n : ℝ) (X r) := by
      rw [← hlog]; exact hprop r hr_pos hr_le
    have hcomm : X s - sp.embed (sp.Q (X s)) = sp.T (n : ℝ) (X r - sp.embed (sp.Q (X r))) := by
      rw [hXs, map_sub, sp.Q_comm_T (n : ℝ) (Nat.cast_nonneg n) (X r)]
    rw [hcomm]
    have hdec := sp.slow_decay n (X r)
    have hXr := hbd r hr_pos hr_le
    have hra : r ^ a = s ^ a * Real.exp (-a * (n : ℝ)) := by
      dsimp [r]
      rw [Real.mul_rpow hs.le (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; ring
    have hexp_comb : Real.exp ((a - sp.delta0) * (n : ℝ)) * Real.exp (-a * (n : ℝ)) =
        Real.exp (-sp.delta0 * (n : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖sp.T (n : ℝ) (X r - sp.embed (sp.Q (X r)))‖
        ≤ sp.C_slow * Real.exp ((a - sp.delta0) * (n : ℝ)) * ‖X r‖ := hdec
      _ ≤ sp.C_slow * Real.exp ((a - sp.delta0) * (n : ℝ)) * (C_X * r ^ a) := by
          gcongr
          exact mul_nonneg sp.C_slow_pos.le (Real.exp_pos _).le
      _ = sp.C_slow * C_X * s ^ a *
          (Real.exp ((a - sp.delta0) * (n : ℝ)) * Real.exp (-a * (n : ℝ))) := by
          rw [hra]; ring
      _ = (sp.C_slow * C_X * s ^ a) * Real.exp (-sp.delta0 * (n : ℝ)) := by
          rw [hexp_comb]
  have htend : Filter.Tendsto (fun n : ℕ => (sp.C_slow * C_X * s ^ a) * Real.exp (-sp.delta0 * (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have hbot : Filter.Tendsto (fun n : ℕ => -sp.delta0 * (n : ℝ)) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith [sp.delta0_pos]) tendsto_natCast_atTop_atTop
    simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul (sp.C_slow * C_X * s ^ a)
  have hzero : ‖X s - sp.embed (sp.Q (X s))‖ ≤ 0 :=
    ge_of_tendsto htend (Filter.Eventually.of_forall hle_n)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

private lemma exp_smul_id_eq {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    (t : ℝ) (f : sp.F) :
    NormedSpace.exp (t • ContinuousLinearMap.id ℝ sp.F) f = Real.exp t • f := by
  have h1 : t • ContinuousLinearMap.id ℝ sp.F = algebraMap ℝ (sp.F →L[ℝ] sp.F) t := by
    ext x; simp [Algebra.algebraMap_eq_smul_one]
  rw [h1]
  have hmap : NormedSpace.exp (algebraMap ℝ (sp.F →L[ℝ] sp.F) t) =
      algebraMap ℝ (sp.F →L[ℝ] sp.F) (NormedSpace.exp t) := by
    have hc : Continuous (algebraMap ℝ (sp.F →L[ℝ] sp.F)) :=
      (algebraMapCLM ℝ (sp.F →L[ℝ] sp.F)).continuous
    simpa using (NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ)
      (algebraMap ℝ (sp.F →L[ℝ] sp.F)) hc t
      ((NormedSpace.expSeries_radius_eq_top ℝ ℝ).symm ▸ edist_lt_top _ _)).symm
  rw [hmap, ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one]
  change (Real.exp t • ContinuousLinearMap.id ℝ sp.F) f = Real.exp t • f
  simp

private lemma exp_add_A_id {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    (t : ℝ) (f : sp.F) :
    NormedSpace.exp (t • sp.L) f = Real.exp (a * t) • NormedSpace.exp (t • sp.A) f := by
  have hsum : t • sp.L = (a * t) • ContinuousLinearMap.id ℝ sp.F + t • sp.A := by
    unfold SpectralSplitAt.A
    rw [smul_sub, smul_smul, mul_comm t a]
    abel
  have hcomm : Commute ((a * t) • ContinuousLinearMap.id ℝ sp.F) (t • sp.A) := by
    have h1 : Commute (ContinuousLinearMap.id ℝ sp.F) sp.A := by
      change (1 : sp.F →L[ℝ] sp.F) * sp.A = sp.A * 1
      simp
    exact (h1.smul_left (a * t)).smul_right t
  have hmul : NormedSpace.exp ((a * t) • ContinuousLinearMap.id ℝ sp.F + t • sp.A) =
      NormedSpace.exp ((a * t) • ContinuousLinearMap.id ℝ sp.F) * NormedSpace.exp (t • sp.A) :=
    NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
      ((NormedSpace.expSeries_radius_eq_top ℝ (sp.F →L[ℝ] sp.F)).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ (sp.F →L[ℝ] sp.F)).symm ▸ edist_lt_top _ _)
  rw [hsum, hmul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, exp_smul_id_eq]

private lemma exp_neg_cancel_A {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    (t : ℝ) (f : sp.F) :
    NormedSpace.exp ((-t) • sp.A) (NormedSpace.exp (t • sp.A) f) = f := by
  have hcomm : Commute ((-t) • sp.A) (t • sp.A) :=
    ((Commute.refl sp.A).smul_left (-t)).smul_right t
  have hmul : NormedSpace.exp ((-t) • sp.A) * NormedSpace.exp (t • sp.A) =
      NormedSpace.exp ((-t) • sp.A + t • sp.A) :=
    (NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
      ((NormedSpace.expSeries_radius_eq_top ℝ (sp.F →L[ℝ] sp.F)).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ (sp.F →L[ℝ] sp.F)).symm ▸ edist_lt_top _ _)).symm
  have h0 : (-t) • sp.A + t • sp.A = 0 := by rw [← add_smul, neg_add_cancel, zero_smul]
  rw [h0, NormedSpace.exp_zero] at hmul
  have happ := congrArg (fun T : sp.F →L[ℝ] sp.F => T f) hmul
  simpa [ContinuousLinearMap.mul_def] using happ

/-- Fast-subspace matrix evolution, one-sided/interior log-time ODE (`s ∂_s Z(s) = (L - a I) Z(s)`),
and `|Z(s)|_* ≤ |Z(S)|_*` monotonicity on ALL positive times `s ∈ [σ, S]` (including both
positive initial endpoint `s = σ > 0` and terminal endpoint `s = S`). -/
theorem fast_subspace_ode_and_mono
    {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    {σ S : ℝ} (hσ0 : 0 ≤ σ) (hσS : σ < S)
    (ZH X : ℝ → EnergySpace)
    (hX_eq : ∀ s ∈ Set.Icc σ S, 0 < s → X s = (s ^ a) • ZH s)
    (hX_mem : ∀ s ∈ Set.Icc σ S, 0 < s → X s ∈ sp.subspace)
    (hX_prop : ∀ r ∈ Set.Icc σ S, 0 < r → ∀ s ∈ Set.Icc σ S, r ≤ s →
      X s = sp.T (Real.log (s / r)) (X r)) :
    (∀ s ∈ Set.Icc σ S, 0 < s → ZH s ∈ sp.subspace) ∧
    (∀ s ∈ Set.Icc σ S, 0 < s → sp.embed (sp.P (ZH s).1) = ZH s) ∧
    (∀ s ∈ Set.Icc σ S, 0 < s →
      sp.P (ZH s).1 = NormedSpace.exp ((Real.log (s / S)) • sp.A) (sp.P (ZH S).1)) ∧
    (∀ s ∈ Set.Icc σ S, 0 < s →
      HasDerivWithinAt (fun q : ℝ => sp.P (ZH q).1)
        (s⁻¹ • sp.A (sp.P (ZH s).1)) (Set.Icc σ S) s) ∧
    (∀ s ∈ Set.Icc σ S, 0 < s → sp.lyapNorm (sp.P (ZH s).1) ≤ sp.lyapNorm (sp.P (ZH S).1)) := by
  have hS_pos : 0 < S := lt_of_le_of_lt hσ0 hσS
  have hZH_mem : ∀ s ∈ Set.Icc σ S, 0 < s → ZH s ∈ sp.subspace := by
    intro s hs hs_pos
    rcases hX_mem s hs hs_pos with ⟨f, hf⟩
    refine ⟨(s ^ (-a)) • f, ?_⟩
    rw [map_smul, hf, hX_eq s hs hs_pos, smul_smul, ← Real.rpow_add hs_pos, neg_add_cancel,
      Real.rpow_zero, one_smul]
  have hP_eq : ∀ s ∈ Set.Icc σ S, 0 < s → sp.embed (sp.P (ZH s).1) = ZH s := by
    intro s hs hs_pos
    rcases hZH_mem s hs hs_pos with ⟨f, hf⟩
    rw [← hf]
    unfold SpectralSplitAt.P
    rw [compactTestProj_apply_embed sp.proj f]
  have hZ_formula : ∀ s ∈ Set.Icc σ S, 0 < s →
      sp.P (ZH s).1 = NormedSpace.exp ((Real.log (s / S)) • sp.A) (sp.P (ZH S).1) := by
    intro s hs hs_pos
    have hlog_nn : 0 ≤ Real.log (S / s) := Real.log_nonneg ((one_le_div hs_pos).mpr hs.2)
    have hXS := hX_prop s hs hs_pos S ⟨hσS.le, le_rfl⟩ hs.2
    rw [hX_eq S ⟨hσS.le, le_rfl⟩ hS_pos, hX_eq s hs hs_pos,
      ← hP_eq S ⟨hσS.le, le_rfl⟩ hS_pos, ← hP_eq s hs hs_pos,
      ← map_smul, ← map_smul, sp.T_on_F (Real.log (S / s)) hlog_nn] at hXS
    have hinj := sp.embed.injective hXS
    rw [map_smul, exp_add_A_id] at hinj
    have hpow_eq : s ^ a * Real.exp (a * Real.log (S / s)) = S ^ a := by
      rw [mul_comm a (Real.log (S / s)), Real.exp_mul, Real.exp_log (div_pos hS_pos hs_pos),
        Real.div_rpow hS_pos.le hs_pos.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hs_pos a).ne']
    have hZ_fwd : sp.P (ZH S).1 = NormedSpace.exp ((Real.log (S / s)) • sp.A) (sp.P (ZH s).1) := by
      have h1 : (S ^ a) • sp.P (ZH S).1 =
          (S ^ a) • NormedSpace.exp ((Real.log (S / s)) • sp.A) (sp.P (ZH s).1) := by
        rw [hinj, smul_smul, hpow_eq]
      have hSa : (S ^ a) ≠ 0 := (Real.rpow_pos_of_pos hS_pos a).ne'
      exact smul_right_injective sp.F hSa h1
    have hneg_log : -Real.log (S / s) = Real.log (s / S) := by
      rw [← Real.log_inv, inv_div]
    rw [hZ_fwd, ← hneg_log, exp_neg_cancel_A]
  have hderiv : ∀ s ∈ Set.Icc σ S, 0 < s →
      HasDerivWithinAt (fun q : ℝ => sp.P (ZH q).1)
        (s⁻¹ • sp.A (sp.P (ZH s).1)) (Set.Icc σ S) s := by
    intro s hs hs_pos
    let Z_S := sp.P (ZH S).1
    have hlog_d : HasDerivAt (fun q : ℝ => Real.log (q / S)) s⁻¹ s := by
      have hdiv : HasDerivAt (fun q : ℝ => q / S) (1 / S) s :=
        (hasDerivAt_id s).div_const S
      have hne : s / S ≠ 0 := (div_pos hs_pos hS_pos).ne'
      have hcomp := hdiv.log hne
      convert hcomp using 1
      field_simp [hs_pos.ne', hS_pos.ne']
    have hexp_d : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • sp.A) Z_S)
        (sp.A (NormedSpace.exp ((Real.log (s / S)) • sp.A) Z_S)) (Real.log (s / S)) := by
      have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • sp.A))
          (NormedSpace.exp ((Real.log (s / S)) • sp.A) * sp.A) (Real.log (s / S)) :=
        hasDerivAt_exp_smul_const sp.A (Real.log (s / S))
      have hev : HasFDerivAt (ContinuousLinearMap.apply ℝ sp.F Z_S)
          (ContinuousLinearMap.apply ℝ sp.F Z_S)
          (NormedSpace.exp ((Real.log (s / S)) • sp.A)) :=
        (ContinuousLinearMap.apply ℝ sp.F Z_S).hasFDerivAt
      have happ := hev.comp_hasDerivAt (Real.log (s / S)) h1
      have hcomm : Commute ((Real.log (s / S)) • sp.A) sp.A :=
        (Commute.refl sp.A).smul_left _
      have hcomm_e : NormedSpace.exp ((Real.log (s / S)) • sp.A) * sp.A =
          sp.A * NormedSpace.exp ((Real.log (s / S)) • sp.A) := hcomm.exp_left
      simpa [Function.comp_def, hcomm_e, ContinuousLinearMap.mul_def] using happ
    have hcomp_full : HasDerivAt (fun q : ℝ => NormedSpace.exp ((Real.log (q / S)) • sp.A) Z_S)
        (s⁻¹ • sp.A (NormedSpace.exp ((Real.log (s / S)) • sp.A) Z_S)) s := by
      simpa [Function.comp_def] using hexp_d.scomp s hlog_d
    rw [← hZ_formula s hs hs_pos] at hcomp_full
    have hwd : HasDerivWithinAt (fun q : ℝ => NormedSpace.exp ((Real.log (q / S)) • sp.A) Z_S)
        (s⁻¹ • sp.A (sp.P (ZH s).1)) (Set.Icc σ S) s := hcomp_full.hasDerivWithinAt
    refine hwd.congr_of_eventuallyEq ?_ (hZ_formula s hs hs_pos)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs_pos), self_mem_nhdsWithin] with q hq_pos hq_mem
    exact hZ_formula q hq_mem hq_pos
  have hmono : ∀ s ∈ Set.Icc σ S, 0 < s →
      sp.lyapNorm (sp.P (ZH s).1) ≤ sp.lyapNorm (sp.P (ZH S).1) := by
    intro s hs hs_pos
    have hlog_nn : 0 ≤ Real.log (S / s) := Real.log_nonneg ((one_le_div hs_pos).mpr hs.2)
    have hneg_log : Real.log (s / S) = -Real.log (S / s) := by
      rw [← Real.log_inv, inv_div]
    rw [hZ_formula s hs hs_pos, hneg_log]
    exact lyapNorm_exp_neg_le sp hlog_nn (sp.P (ZH S).1)
  exact ⟨hZH_mem, hP_eq, hZ_formula, hderiv, hmono⟩

end NavierStokesPrevalence
