-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Analysis.Profile
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff
open MeasureTheory Filter Topology

/-! ## Section 3: Exponent Selection, Expanding Lyapunov Norm, and Dyadic Annular Sum -/

/-- Existence of a spectral-gap exponent `a ∈ (λ, 1/4)` with `Real.exp a ∉ specRadii` (avoiding the
preimage of any countable set `specRadii` under `Real.exp`), using `λ ≤ 0.24 < 1/4` and
uncountability of `(λ, 1/4)`. -/
theorem exists_spectral_gap_exponent
    (c : CIJPProfileData) (specRadii : Set ℝ) (hcnt : specRadii.Countable) :
    ∃ a : ℝ, c.lam < a ∧ a < (1 : ℝ) / 4 ∧ Real.exp a ∉ specRadii := by
  have hlt : c.lam < (1 : ℝ) / 4 := by
    have := c.lam_bounds.2
    linarith
  have hunc : ¬ (Set.Ioo c.lam ((1 : ℝ) / 4)).Countable := by
    intro hcnt_ioo
    have hcard : Cardinal.mk (Set.Ioo c.lam ((1 : ℝ) / 4)) ≤ Cardinal.aleph0 :=
      Cardinal.mk_le_aleph0_iff.mpr hcnt_ioo
    rw [Cardinal.mk_Ioo_real hlt] at hcard
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hcard
  have hpre : (Real.exp ⁻¹' specRadii).Countable :=
    hcnt.preimage Real.exp_injective
  have hne : (Set.Ioo c.lam ((1 : ℝ) / 4) \ (Real.exp ⁻¹' specRadii)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact hunc (hpre.mono hempty)
  rcases hne with ⟨a, ⟨ha1, ha2⟩, ha3⟩
  exact ⟨a, ha1, ha2, ha3⟩

/-- Exact Section 3 dyadic annular geometric series:
for `d = 1/2 + 2a` (`a < 1/4`, so `2d - 2 = 4a - 1 < 0`) and `s > 0`,
`∑_{k=0}^∞ (2^k √s)^{2d - 2} = s^{d - 1} / (1 - 2^{4a - 1})`. -/
theorem dyadic_annular_sum_eq {a s : ℝ} (ha : a < (1 : ℝ) / 4) (hs : 0 < s) :
    let d := (1 : ℝ) / 2 + 2 * a
    ∑' k : ℕ, ((2 : ℝ) ^ k * Real.sqrt s) ^ (2 * d - 2) =
      s ^ (d - 1) / (1 - (2 : ℝ) ^ (4 * a - 1)) := by
  dsimp only
  have hexp : 2 * ((1 : ℝ) / 2 + 2 * a) - 2 = 4 * a - 1 := by ring
  have hneg : 4 * a - 1 < 0 := by linarith
  have hr_pos : 0 < (2 : ℝ) ^ (4 * a - 1) := Real.rpow_pos_of_pos two_pos _
  have hr_lt : (2 : ℝ) ^ (4 * a - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hneg
  have hterm : ∀ k : ℕ,
      ((2 : ℝ) ^ k * Real.sqrt s) ^ (2 * ((1 : ℝ) / 2 + 2 * a) - 2) =
        ((2 : ℝ) ^ (4 * a - 1)) ^ k * s ^ (((1 : ℝ) / 2 + 2 * a) - 1) := by
    intro k
    rw [Real.mul_rpow (pow_nonneg zero_le_two k) (Real.sqrt_nonneg s)]
    have h1 : ((2 : ℝ) ^ k) ^ (2 * ((1 : ℝ) / 2 + 2 * a) - 2) =
        ((2 : ℝ) ^ (4 * a - 1)) ^ k := by
      rw [hexp, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, mul_comm,
        Real.rpow_mul zero_le_two, Real.rpow_natCast]
    have h2 : (Real.sqrt s) ^ (2 * ((1 : ℝ) / 2 + 2 * a) - 2) =
        s ^ (((1 : ℝ) / 2 + 2 * a) - 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]
      congr 1; ring
    rw [h1, h2]
  simp_rw [hterm, tsum_mul_right, tsum_geometric_of_lt_one hr_pos.le hr_lt]
  ring

/-! ## Expanding Lyapunov Norm Properties on Finite-Dimensional `F` -/

private lemma exp_neg_commute_A {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a) (r : ℝ) :
    NormedSpace.exp ((-r) • sp.A) * sp.A = sp.A * NormedSpace.exp ((-r) • sp.A) := by
  have hcomm : Commute ((-r) • sp.A) sp.A := (Commute.refl sp.A).smul_left (-r)
  exact hcomm.exp_left

private lemma exp_neg_apply_A {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    (r : ℝ) (f : sp.F) :
    NormedSpace.exp ((-r) • sp.A) (sp.A f) = sp.A (NormedSpace.exp ((-r) • sp.A) f) := by
  have h := congrArg (fun T : sp.F →L[ℝ] sp.F => T f) (exp_neg_commute_A sp r)
  simpa [ContinuousLinearMap.mul_def] using h

private lemma hasDerivAt_exp_neg_smul {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    (f : sp.F) (r : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ((-t) • sp.A) f)
      (-(NormedSpace.exp ((-r) • sp.A) (sp.A f))) r := by
  have hexp : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (-sp.A)))
      (NormedSpace.exp (r • (-sp.A)) * (-sp.A)) r :=
    hasDerivAt_exp_smul_const (-sp.A) r
  have heq : (fun t : ℝ => NormedSpace.exp (t • (-sp.A))) =
      (fun t : ℝ => NormedSpace.exp ((-t) • sp.A)) := by
    ext t; simp [smul_neg, neg_smul]
  rw [heq] at hexp
  have hev : HasFDerivAt (ContinuousLinearMap.apply ℝ sp.F f)
      (ContinuousLinearMap.apply ℝ sp.F f) (NormedSpace.exp ((-r) • sp.A)) :=
    (ContinuousLinearMap.apply ℝ sp.F f).hasFDerivAt
  have happ := hev.comp_hasDerivAt r hexp
  simpa [Function.comp_def, smul_neg, neg_smul, ContinuousLinearMap.mul_def, map_neg] using happ

theorem integrableOn_lyap_integrand_pub {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    (f g : sp.F) :
    IntegrableOn (fun r : ℝ =>
      inner ℝ (NormedSpace.exp ((-r) • sp.A) f) (NormedSpace.exp ((-r) • sp.A) g))
      (Set.Ioi (0 : ℝ)) := by
  have hcont_exp : Continuous (fun r : ℝ => NormedSpace.exp ((-r) • sp.A)) := by
    have h1 : Continuous (NormedSpace.exp : (sp.F →L[ℝ] sp.F) → (sp.F →L[ℝ] sp.F)) :=
      continuous_iff_continuousAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt
    exact h1.comp (continuous_neg.smul continuous_const)
  have hcont : Continuous (fun r : ℝ =>
      inner ℝ (NormedSpace.exp ((-r) • sp.A) f) (NormedSpace.exp ((-r) • sp.A) g)) := by
    have h1 : Continuous (fun r : ℝ => NormedSpace.exp ((-r) • sp.A) f) :=
      (ContinuousLinearMap.apply ℝ sp.F f).continuous.comp hcont_exp
    have h2 : Continuous (fun r : ℝ => NormedSpace.exp ((-r) • sp.A) g) :=
      (ContinuousLinearMap.apply ℝ sp.F g).continuous.comp hcont_exp
    exact h1.inner h2
  have hdom : IntegrableOn (fun r : ℝ =>
      (sp.C_exp ^ 2 * ‖f‖ * ‖g‖) * Real.exp (-(2 * sp.gamma_exp) * r)) (Set.Ioi (0 : ℝ)) := by
    have hneg : -(2 * sp.gamma_exp) < 0 := by linarith [sp.gamma_exp_pos]
    exact (integrableOn_exp_mul_Ioi hneg 0).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 ≤ r := le_of_lt hr
  have hf := sp.exp_decay r hr0 f
  have hg := sp.exp_decay r hr0 g
  calc ‖inner ℝ (NormedSpace.exp ((-r) • sp.A) f) (NormedSpace.exp ((-r) • sp.A) g)‖
      ≤ ‖NormedSpace.exp ((-r) • sp.A) f‖ * ‖NormedSpace.exp ((-r) • sp.A) g‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ (sp.C_exp * Real.exp (-sp.gamma_exp * r) * ‖f‖) *
        (sp.C_exp * Real.exp (-sp.gamma_exp * r) * ‖g‖) :=
        mul_le_mul hf hg (norm_nonneg _) (by positivity [sp.C_exp_pos])
    _ = (sp.C_exp ^ 2 * ‖f‖ * ‖g‖) * Real.exp (-(2 * sp.gamma_exp) * r) := by
        have hexp2 : Real.exp (-sp.gamma_exp * r) * Real.exp (-sp.gamma_exp * r) =
            Real.exp (-(2 * sp.gamma_exp) * r) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (sp.C_exp * Real.exp (-sp.gamma_exp * r) * ‖f‖) *
              (sp.C_exp * Real.exp (-sp.gamma_exp * r) * ‖g‖)
            = (sp.C_exp ^ 2 * ‖f‖ * ‖g‖) *
              (Real.exp (-sp.gamma_exp * r) * Real.exp (-sp.gamma_exp * r)) := by ring
          _ = (sp.C_exp ^ 2 * ‖f‖ * ‖g‖) * Real.exp (-(2 * sp.gamma_exp) * r) := by rw [hexp2]

lemma lyapNormSq_nonneg {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a) (f : sp.F) :
    0 ≤ sp.lyapNormSq f :=
  integral_nonneg (fun _ => sq_nonneg _)

/-- Exact Section 3 expanding Lyapunov identity: `2 (f, A f)_* = ‖f‖²` for all `f ∈ F`. -/
theorem lyapInner_self_A {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a) (f : sp.F) :
    2 * sp.lyapInner f (sp.A f) = ‖f‖ ^ 2 := by
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => ‖NormedSpace.exp ((-t) • sp.A) f‖ ^ 2)
        (-(2 * inner ℝ (NormedSpace.exp ((-r) • sp.A) f)
          (NormedSpace.exp ((-r) • sp.A) (sp.A f)))) r := by
    intro r _
    have h1 := hasDerivAt_exp_neg_smul sp f r
    have h2 : HasDerivAt (fun t : ℝ => inner ℝ (NormedSpace.exp ((-t) • sp.A) f)
        (NormedSpace.exp ((-t) • sp.A) f))
        (inner ℝ (NormedSpace.exp ((-r) • sp.A) f) (-(NormedSpace.exp ((-r) • sp.A) (sp.A f))) +
         inner ℝ (-(NormedSpace.exp ((-r) • sp.A) (sp.A f))) (NormedSpace.exp ((-r) • sp.A) f)) r :=
      h1.inner ℝ h1
    have heq : (fun t : ℝ => ‖NormedSpace.exp ((-t) • sp.A) f‖ ^ 2) =
        (fun t : ℝ => inner ℝ (NormedSpace.exp ((-t) • sp.A) f)
          (NormedSpace.exp ((-t) • sp.A) f)) := by
      ext t; exact (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    convert h2 using 1
    rw [inner_neg_right, inner_neg_left, real_inner_comm]
    ring
  have hint : IntegrableOn (fun r : ℝ =>
      -(2 * inner ℝ (NormedSpace.exp ((-r) • sp.A) f)
        (NormedSpace.exp ((-r) • sp.A) (sp.A f)))) (Set.Ioi (0 : ℝ)) :=
    ((integrableOn_lyap_integrand_pub sp f (sp.A f)).const_mul 2).neg
  have htend : Filter.Tendsto (fun r : ℝ => ‖NormedSpace.exp ((-r) • sp.A) f‖ ^ 2)
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun r : ℝ => (sp.C_exp * ‖f‖) ^ 2 * Real.exp (-(2 * sp.gamma_exp) * r))
      ?_ (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) ?_
    · have h0 : Filter.Tendsto (fun r : ℝ => -(2 * sp.gamma_exp) * r) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith [sp.gamma_exp_pos]) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h0).const_mul ((sp.C_exp * ‖f‖) ^ 2)
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with r hr
      have hle := sp.exp_decay r hr f
      have hsq : ‖NormedSpace.exp ((-r) • sp.A) f‖ ^ 2 ≤
          (sp.C_exp * Real.exp (-sp.gamma_exp * r) * ‖f‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hexp2 : Real.exp (-sp.gamma_exp * r) ^ 2 = Real.exp (-(2 * sp.gamma_exp) * r) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      calc ‖NormedSpace.exp ((-r) • sp.A) f‖ ^ 2
          ≤ (sp.C_exp * Real.exp (-sp.gamma_exp * r) * ‖f‖) ^ 2 := hsq
        _ = (sp.C_exp * ‖f‖) ^ 2 * Real.exp (-sp.gamma_exp * r) ^ 2 := by ring
        _ = (sp.C_exp * ‖f‖) ^ 2 * Real.exp (-(2 * sp.gamma_exp) * r) := by rw [hexp2]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun r hr => hderiv r hr) hint htend
  have h0val : ‖NormedSpace.exp ((-(0 : ℝ)) • sp.A) f‖ ^ 2 = ‖f‖ ^ 2 := by
    simp [NormedSpace.exp_zero]
  rw [h0val, integral_neg, integral_const_mul] at hftc
  unfold SpectralSplitAt.lyapInner
  linarith

/-- Cauchy--Schwarz inequality for the expanding Lyapunov inner product:
`|(f, g)_*| ≤ |f|_* |g|_*`. -/
lemma abs_lyapInner_le {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a) (f g : sp.F) :
    |sp.lyapInner f g| ≤ sp.lyapNorm f * sp.lyapNorm g := by
  have hquad : ∀ t : ℝ, 0 ≤ sp.lyapNormSq (f + t • g) := fun t => lyapNormSq_nonneg sp _
  have hexpand : ∀ t : ℝ,
      sp.lyapNormSq (f + t • g) =
        sp.lyapNormSq f + 2 * t * sp.lyapInner f g + t ^ 2 * sp.lyapNormSq g := by
    intro t
    have hfn : ∀ r : ℝ,
        ‖NormedSpace.exp ((-r) • sp.A) (f + t • g)‖ ^ 2 =
          ‖NormedSpace.exp ((-r) • sp.A) f‖ ^ 2 +
            (2 * t) * inner ℝ (NormedSpace.exp ((-r) • sp.A) f) (NormedSpace.exp ((-r) • sp.A) g) +
            t ^ 2 * ‖NormedSpace.exp ((-r) • sp.A) g‖ ^ 2 := by
      intro r
      rw [map_add, map_smul, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right]
      ring
    unfold SpectralSplitAt.lyapNormSq SpectralSplitAt.lyapInner
    simp_rw [hfn]
    have hf_int : IntegrableOn (fun r : ℝ => ‖NormedSpace.exp ((-r) • sp.A) f‖ ^ 2) (Set.Ioi 0) := by
      simpa [real_inner_self_eq_norm_sq] using integrableOn_lyap_integrand_pub sp f f
    have hg_int : IntegrableOn (fun r : ℝ => ‖NormedSpace.exp ((-r) • sp.A) g‖ ^ 2) (Set.Ioi 0) := by
      simpa [real_inner_self_eq_norm_sq] using integrableOn_lyap_integrand_pub sp g g
    have hfg_int := integrableOn_lyap_integrand_pub sp f g
    have h12_int : IntegrableOn (fun r : ℝ =>
        ‖NormedSpace.exp ((-r) • sp.A) f‖ ^ 2 +
          2 * t * inner ℝ (NormedSpace.exp ((-r) • sp.A) f) (NormedSpace.exp ((-r) • sp.A) g))
        (Set.Ioi 0) := hf_int.add (hfg_int.const_mul (2 * t))
    rw [integral_add h12_int (hg_int.const_mul (t ^ 2)),
      integral_add hf_int (hfg_int.const_mul (2 * t)),
      integral_const_mul, integral_const_mul]
  have hdisc : sp.lyapInner f g ^ 2 ≤ sp.lyapNormSq f * sp.lyapNormSq g := by
    by_cases hgz : sp.lyapNormSq g = 0
    · rw [hgz, mul_zero]
      by_contra hpos
      push Not at hpos
      have hne : sp.lyapInner f g ≠ 0 := by intro hz; rw [hz] at hpos; norm_num at hpos
      let t := -(sp.lyapNormSq f + 1) / (2 * sp.lyapInner f g)
      have hq := hquad t
      rw [hexpand t, hgz, mul_zero, add_zero] at hq
      have hcalc : 2 * t * sp.lyapInner f g = -(sp.lyapNormSq f + 1) := by
        dsimp [t]; field_simp [hne]
      linarith
    · have hgpos : 0 < sp.lyapNormSq g := lt_of_le_of_ne (lyapNormSq_nonneg sp g) (Ne.symm hgz)
      let t := -(sp.lyapInner f g) / sp.lyapNormSq g
      have hq := hquad t
      rw [hexpand t] at hq
      have hcalc : sp.lyapNormSq f + 2 * t * sp.lyapInner f g + t ^ 2 * sp.lyapNormSq g =
          (sp.lyapNormSq f * sp.lyapNormSq g - sp.lyapInner f g ^ 2) / sp.lyapNormSq g := by
        dsimp [t]; field_simp [hgpos.ne']; ring
      rw [hcalc] at hq
      have hnum : 0 ≤ sp.lyapNormSq f * sp.lyapNormSq g - sp.lyapInner f g ^ 2 := by
        exact (div_nonneg_iff.mp hq).resolve_right (fun h => by linarith [h.2]) |>.1
      linarith
  have hsqrt := Real.sqrt_le_sqrt hdisc
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (lyapNormSq_nonneg sp f)] at hsqrt
  exact hsqrt

/-- Norm equivalence `c_1 ‖f‖ ≤ |f|_* ≤ c_2 ‖f‖` on `F` (works uniformly for `F = {0}` and `F ≠ {0}`). -/
theorem lyapNorm_equiv {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a) :
    ∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧
      ∀ f : sp.F, c1 * ‖f‖ ≤ sp.lyapNorm f ∧ sp.lyapNorm f ≤ c2 * ‖f‖ := by
  refine ⟨(Real.sqrt (2 * ‖sp.A‖ + 1))⁻¹, sp.C_exp / Real.sqrt (2 * sp.gamma_exp),
    by positivity, by positivity [sp.C_exp_pos, sp.gamma_exp_pos], fun f => ⟨?_, ?_⟩⟩
  · have hAf : sp.lyapNorm (sp.A f) ≤ ‖sp.A‖ * sp.lyapNorm f := by
      have hsq : sp.lyapNormSq (sp.A f) ≤ ‖sp.A‖ ^ 2 * sp.lyapNormSq f := by
        unfold SpectralSplitAt.lyapNormSq
        rw [← integral_const_mul]
        have hf_int : IntegrableOn (fun r : ℝ => ‖NormedSpace.exp ((-r) • sp.A) f‖ ^ 2) (Set.Ioi 0) := by
          simpa [real_inner_self_eq_norm_sq] using integrableOn_lyap_integrand_pub sp f f
        have hAf_int : IntegrableOn (fun r : ℝ => ‖NormedSpace.exp ((-r) • sp.A) (sp.A f)‖ ^ 2) (Set.Ioi 0) := by
          simpa [real_inner_self_eq_norm_sq] using integrableOn_lyap_integrand_pub sp (sp.A f) (sp.A f)
        refine setIntegral_mono_on hAf_int (hf_int.const_mul _) measurableSet_Ioi fun r _ => ?_
        rw [exp_neg_apply_A sp r f]
        have hle : ‖sp.A (NormedSpace.exp ((-r) • sp.A) f)‖ ≤
            ‖sp.A‖ * ‖NormedSpace.exp ((-r) • sp.A) f‖ := sp.A.le_opNorm _
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
      exact hsqrt
    have hnorm_sq : ‖f‖ ^ 2 ≤ (2 * ‖sp.A‖ + 1) * sp.lyapNorm f ^ 2 := by
      have hid := lyapInner_self_A sp f
      have hcs := abs_lyapInner_le sp f (sp.A f)
      have hle1 : sp.lyapInner f (sp.A f) ≤ sp.lyapNorm f * sp.lyapNorm (sp.A f) :=
        le_trans (le_abs_self _) hcs
      have hle2 : sp.lyapNorm f * sp.lyapNorm (sp.A f) ≤ ‖sp.A‖ * sp.lyapNorm f ^ 2 := by
        calc sp.lyapNorm f * sp.lyapNorm (sp.A f)
            ≤ sp.lyapNorm f * (‖sp.A‖ * sp.lyapNorm f) :=
              mul_le_mul_of_nonneg_left hAf (Real.sqrt_nonneg _)
          _ = ‖sp.A‖ * sp.lyapNorm f ^ 2 := by ring
      have hnonneg : 0 ≤ sp.lyapNorm f ^ 2 := sq_nonneg _
      nlinarith
    have hsqrt := Real.sqrt_le_sqrt hnorm_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity)] at hsqrt
    have hlyap_nonneg : 0 ≤ sp.lyapNorm f := Real.sqrt_nonneg _
    rw [Real.sqrt_sq hlyap_nonneg] at hsqrt
    have hpos : 0 < Real.sqrt (2 * ‖sp.A‖ + 1) := by positivity
    rw [inv_mul_le_iff₀ hpos]
    exact hsqrt
  · have hsq : sp.lyapNormSq f ≤ (sp.C_exp ^ 2 / (2 * sp.gamma_exp)) * ‖f‖ ^ 2 := by
      unfold SpectralSplitAt.lyapNormSq
      have hf_int : IntegrableOn (fun r : ℝ => ‖NormedSpace.exp ((-r) • sp.A) f‖ ^ 2) (Set.Ioi 0) := by
        simpa [real_inner_self_eq_norm_sq] using integrableOn_lyap_integrand_pub sp f f
      have hneg : -(2 * sp.gamma_exp) < 0 := by linarith [sp.gamma_exp_pos]
      have hexp_int : IntegrableOn (fun r : ℝ => (sp.C_exp ^ 2 * ‖f‖ ^ 2) * Real.exp (-(2 * sp.gamma_exp) * r))
          (Set.Ioi 0) := (integrableOn_exp_mul_Ioi hneg 0).const_mul _
      have hmono : ∫ r in Set.Ioi (0 : ℝ), ‖NormedSpace.exp ((-r) • sp.A) f‖ ^ 2 ≤
          ∫ r in Set.Ioi (0 : ℝ), (sp.C_exp ^ 2 * ‖f‖ ^ 2) * Real.exp (-(2 * sp.gamma_exp) * r) := by
        refine setIntegral_mono_on hf_int hexp_int measurableSet_Ioi fun r hr => ?_
        have hle := sp.exp_decay r (le_of_lt hr) f
        have hpow := pow_le_pow_left₀ (norm_nonneg _) hle 2
        have hexp2 : Real.exp (-sp.gamma_exp * r) ^ 2 = Real.exp (-(2 * sp.gamma_exp) * r) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        calc ‖NormedSpace.exp ((-r) • sp.A) f‖ ^ 2
            ≤ (sp.C_exp * Real.exp (-sp.gamma_exp * r) * ‖f‖) ^ 2 := hpow
          _ = (sp.C_exp ^ 2 * ‖f‖ ^ 2) * Real.exp (-sp.gamma_exp * r) ^ 2 := by ring
          _ = (sp.C_exp ^ 2 * ‖f‖ ^ 2) * Real.exp (-(2 * sp.gamma_exp) * r) := by rw [hexp2]
      have hval : ∫ r in Set.Ioi (0 : ℝ), Real.exp (-(2 * sp.gamma_exp) * r) =
          (2 * sp.gamma_exp)⁻¹ := by
        rw [integral_exp_mul_Ioi hneg 0]
        simp [neg_div, neg_neg]
      rw [integral_const_mul, hval] at hmono
      calc ∫ r in Set.Ioi (0 : ℝ), ‖NormedSpace.exp ((-r) • sp.A) f‖ ^ 2
          ≤ sp.C_exp ^ 2 * ‖f‖ ^ 2 * (2 * sp.gamma_exp)⁻¹ := hmono
        _ = sp.C_exp ^ 2 / (2 * sp.gamma_exp) * ‖f‖ ^ 2 := by ring
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul (by positivity [sp.C_exp_pos, sp.gamma_exp_pos]),
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq sp.C_exp_pos.le,
      Real.sqrt_sq (norm_nonneg _)] at hsqrt
    exact hsqrt

/-- Contraction of the Lyapunov norm backward in log-time: `|e^{-τ A} f|_* ≤ |f|_*` for `τ ≥ 0`. -/
theorem lyapNorm_exp_neg_le {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    {τ : ℝ} (hτ : 0 ≤ τ) (f : sp.F) :
    sp.lyapNorm (NormedSpace.exp ((-τ) • sp.A) f) ≤ sp.lyapNorm f := by
  refine Real.sqrt_le_sqrt ?_
  unfold SpectralSplitAt.lyapNormSq
  have hcomp : ∀ r : ℝ,
      NormedSpace.exp ((-r) • sp.A) (NormedSpace.exp ((-τ) • sp.A) f) =
        NormedSpace.exp ((-(r + τ)) • sp.A) f := by
    intro r
    have hcomm : Commute ((-r) • sp.A) ((-τ) • sp.A) :=
      ((Commute.refl sp.A).smul_left (-r)).smul_right (-τ)
    have hmul : NormedSpace.exp ((-r) • sp.A) * NormedSpace.exp ((-τ) • sp.A) =
        NormedSpace.exp ((-r) • sp.A + (-τ) • sp.A) :=
      (NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
        ((NormedSpace.expSeries_radius_eq_top ℝ (sp.F →L[ℝ] sp.F)).symm ▸ edist_lt_top _ _)
        ((NormedSpace.expSeries_radius_eq_top ℝ (sp.F →L[ℝ] sp.F)).symm ▸ edist_lt_top _ _)).symm
    have hsum : (-r) • sp.A + (-τ) • sp.A = (-(r + τ)) • sp.A := by
      rw [← add_smul]; congr 1; ring
    rw [hsum] at hmul
    have happ := congrArg (fun T : sp.F →L[ℝ] sp.F => T f) hmul
    simpa [ContinuousLinearMap.mul_def] using happ
  simp_rw [hcomp]
  have hshift :
      ∫ r in Set.Ioi (0 : ℝ), ‖NormedSpace.exp ((-(r + τ)) • sp.A) f‖ ^ 2 =
        ∫ u in Set.Ioi τ, ‖NormedSpace.exp ((-u) • sp.A) f‖ ^ 2 := by
    have hmp := measurePreserving_add_right (volume : Measure ℝ) τ
    have hpre : (fun r : ℝ => r + τ) ⁻¹' Set.Ioi τ = Set.Ioi (0 : ℝ) := by
      ext r; simp
    rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_addRight τ)
      (fun u : ℝ => ‖NormedSpace.exp ((-u) • sp.A) f‖ ^ 2) (Set.Ioi τ), hpre]
  rw [hshift]
  have hf_int : IntegrableOn (fun u : ℝ => ‖NormedSpace.exp ((-u) • sp.A) f‖ ^ 2) (Set.Ioi 0) := by
    simpa [real_inner_self_eq_norm_sq] using integrableOn_lyap_integrand_pub sp f f
  exact setIntegral_mono_set hf_int
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi hτ))

/-- Bundled Lyapunov-norm & dyadic-sum properties for any `SpectralSplitAt c a` (`λ < a < 1/4`). -/
theorem lyapunov_and_dyadic_bundle
    (c : CIJPProfileData) (a : ℝ) (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4)
    (sp : SpectralSplitAt c a) :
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
  dsimp only
  have hlam : (23 / 100 : ℝ) ≤ c.lam := c.lam_bounds.1
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
    lyapNorm_equiv sp, lyapInner_self_A sp, fun τ hτ f => lyapNorm_exp_neg_le sp hτ f,
    fun s hs => dyadic_annular_sum_eq ha2 hs⟩

end NavierStokesPrevalence
