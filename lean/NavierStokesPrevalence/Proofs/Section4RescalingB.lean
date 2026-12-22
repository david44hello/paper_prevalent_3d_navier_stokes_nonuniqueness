-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Analysis.Profile
public import NavierStokesPrevalence.Proofs.Section2Cutoff
public import NavierStokesPrevalence.Proofs.Section3Lyapunov
public import NavierStokesPrevalence.Proofs.Section3Lemma31Full
public import NavierStokesPrevalence.Proofs.Section4Helpers
public import NavierStokesPrevalence.Proofs.Section4GlobalBound
public import NavierStokesPrevalence.Proofs.Section4Rescaling
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology

/-! ## Section 4 Rescaling Part B: `L^{10/3}`, Nonlinear Pressure Decay, Equicontinuity, Initial Trace -/

/-- Auxiliary `L^2` weak-solenoidality preservation under spatial mollification `J_h`. -/
lemma isWeaklyDivFree_mollify (ker : MollifierKernel) {h : ℝ} (hh : 0 < h)
    (u : EnergySpace) :
    ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ →
      ∫ x : Space3, inner ℝ (mollify ker h u.1 x) (gradScalar φ x) = 0 := by
  intro φ hφ
  let K : Space3 → ℝ := fun z => h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • z)
  have hK_nn : ∀ z : Space3, 0 ≤ K z := fun z => mul_nonneg (Real.rpow_nonneg hh.le _) (ker.nonneg _)
  have hK_cont : Continuous K := continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul h⁻¹))
  have hK_supp : HasCompactSupport K :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) h)
      (Set.Subset.trans (mollifier_kernel_support_subset ker hh) Metric.ball_subset_closedBall)
  have hK_int : Integrable K volume := hK_cont.integrable_of_hasCompactSupport hK_supp
  have hgrad_mem : MemLp (gradScalar φ) 2 volume :=
    (continuous_gradScalar_of_smooth hφ.1).memLp_of_hasCompactSupport (hasCompactSupport_gradScalar hφ)
  -- Express `mollify ker h u.1 x = ∫ z, K z • u.1 (x - z)` and swap integrals by Fubini!
  have hrew : ∀ x : Space3, inner ℝ (mollify ker h u.1 x) (gradScalar φ x) =
      ∫ z : Space3, K z * inner ℝ (u.1 (x - z)) (gradScalar φ x) := by
    intro x
    have h1 : mollify ker h u.1 x = ∫ z : Space3, K z • u.1 (x - z) := by
      unfold mollify
      have := integral_sub_left_eq_self (μ := (volume : Measure Space3)) (fun y => K (x - y) • u.1 y) x
      simpa [K, sub_sub_cancel] using this.symm
    have hint : Integrable (fun z : Space3 => K z • u.1 (x - z)) volume := by
      have hK2 : MemLp K 2 volume := hK_cont.memLp_of_hasCompactSupport hK_supp
      have hu_s : MemLp (fun z : Space3 => u.1 (x - z)) 2 volume :=
        (Lp.memLp u.1).comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
      refine (hK2.integrable_mul hu_s.norm).mono' (hK_cont.aestronglyMeasurable.smul hu_s.aestronglyMeasurable) ?_
      filter_upwards with z
      rw [norm_smul, Real.norm_of_nonneg (hK_nn z)]; rfl
    rw [h1, real_inner_comm]
    change (innerSL ℝ (gradScalar φ x)) (∫ z : Space3, K z • u.1 (x - z)) = _
    rw [← ContinuousLinearMap.integral_comp_comm _ hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    change inner ℝ (gradScalar φ x) (K z • u.1 (x - z)) = K z * inner ℝ (u.1 (x - z)) (gradScalar φ x)
    rw [real_inner_comm, real_inner_smul_left]
  have hprod_int : Integrable (fun p : Space3 × Space3 => K p.2 * inner ℝ (u.1 (p.1 - p.2)) (gradScalar φ p.1))
      ((volume : Measure Space3).prod (volume : Measure Space3)) := by
    have hqmp : QuasiMeasurePreserving (fun p : Space3 × Space3 => p.1 - p.2) (volume.prod volume) volume := by
      have hsub_meas : Measurable (fun p : Space3 × Space3 => p.1 - p.2) :=
        continuous_fst.measurable.sub continuous_snd.measurable
      refine ⟨hsub_meas, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
      rw [Measure.map_apply hsub_meas hs, Measure.prod_apply (hs.preimage hsub_meas)]
      have hsec : ∀ x : Space3, volume {y : Space3 | x - y ∈ s} = 0 := fun x => by
        have h1 := (Measure.measurePreserving_sub_left (volume : Measure Space3) x).measure_preimage hs.nullMeasurableSet
        simpa [Set.preimage, h0] using h1
      change ∫⁻ x : Space3, volume {y : Space3 | x - y ∈ s} = 0; simp [hsec]
    have hmeas : AEStronglyMeasurable (fun p : Space3 × Space3 => K p.2 * inner ℝ (u.1 (p.1 - p.2)) (gradScalar φ p.1))
        (volume.prod volume) :=
      (hK_cont.comp continuous_snd).aestronglyMeasurable.mul
        (((Lp.memLp u.1).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).inner
          ((continuous_gradScalar_of_smooth hφ.1).comp continuous_fst).aestronglyMeasurable)
    refine (integrable_prod_iff' hmeas).mpr ⟨Filter.Eventually.of_forall fun z => ?_, ?_⟩
    · have hu_s : MemLp (fun x : Space3 => u.1 (x - z)) 2 volume :=
        (Lp.memLp u.1).comp_measurePreserving (measurePreserving_sub_right volume z)
      exact (memLp_integrable_inner hu_s hgrad_mem).const_mul (K z)
    · have hmeas_z : AEStronglyMeasurable (fun z : Space3 => ∫ x : Space3, ‖K z * inner ℝ (u.1 (x - z)) (gradScalar φ x)‖) volume :=
        (hmeas.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right'
      refine (hK_int.const_mul (‖u.1‖ * ‖hgrad_mem.toLp (gradScalar φ)‖)).mono' hmeas_z ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hu_s : MemLp (fun x : Space3 => u.1 (x - z)) 2 volume :=
        (Lp.memLp u.1).comp_measurePreserving (measurePreserving_sub_right volume z)
      have hpt : (fun x : Space3 => ‖K z * inner ℝ (u.1 (x - z)) (gradScalar φ x)‖) =
          fun x => K z * |inner ℝ (u.1 (x - z)) (gradScalar φ x)| := by
        ext x; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn z)]
      rw [hpt, integral_const_mul, mul_comm (‖u.1‖ * _)]
      refine mul_le_mul_of_nonneg_left ?_ (hK_nn z)
      have hcs : ∫ x : Space3, |inner ℝ (u.1 (x - z)) (gradScalar φ x)| ≤
          ‖u.1‖ * ‖hgrad_mem.toLp (gradScalar φ)‖ := by
        let f1 := hu_s.norm.toLp _
        let f2 := hgrad_mem.norm.toLp _
        have h12 : ∫ x : Space3, ‖u.1 (x - z)‖ * ‖gradScalar φ x‖ = inner ℝ f1 f2 := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hu_s.norm.coeFn_toLp, hgrad_mem.norm.coeFn_toLp] with x hx1 hx2
          rw [hx1, hx2, real_inner_eq_re_inner]; simp [RCLike.inner_apply, mul_comm]
        have hn1 : ‖f1‖ = ‖u.1‖ := by
          have hsq : ‖f1‖ ^ 2 = ‖u.1‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def, show ‖u.1‖ ^ 2 = ‖u‖ ^ 2 from rfl, energySpace_norm_sq_eq' u]
            calc ∫ x : Space3, inner ℝ (f1 x) (f1 x) = ∫ x : Space3, ‖u.1 (x - z)‖ ^ 2 := by
                  refine integral_congr_ae ?_
                  filter_upwards [hu_s.norm.coeFn_toLp] with x hx
                  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
              _ = ∫ y : Space3, ‖u.1 y‖ ^ 2 := integral_sub_right_eq_self (fun y => ‖u.1 y‖ ^ 2) z
          nlinarith [norm_nonneg f1, norm_nonneg u.1]
        have hn2 : ‖f2‖ = ‖hgrad_mem.toLp (gradScalar φ)‖ := by
          have hsq : ‖f2‖ ^ 2 = ‖hgrad_mem.toLp (gradScalar φ)‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hgrad_mem.norm.coeFn_toLp, hgrad_mem.coeFn_toLp] with x hx1 hx2
            rw [hx1, hx2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg f2, norm_nonneg (hgrad_mem.toLp (gradScalar φ))]
        calc ∫ x : Space3, |inner ℝ (u.1 (x - z)) (gradScalar φ x)|
            ≤ ∫ x : Space3, ‖u.1 (x - z)‖ * ‖gradScalar φ x‖ :=
              integral_mono (memLp_integrable_inner hu_s hgrad_mem).abs (hu_s.norm.integrable_mul hgrad_mem.norm)
                (fun x => abs_real_inner_le_norm _ _)
          _ = inner ℝ f1 f2 := h12
          _ ≤ |inner ℝ f1 f2| := le_abs_self _
          _ ≤ ‖f1‖ * ‖f2‖ := abs_real_inner_le_norm f1 f2
          _ = ‖u.1‖ * ‖hgrad_mem.toLp (gradScalar φ)‖ := by rw [hn1, hn2]
      exact hcs
  simp_rw [hrew]
  rw [integral_integral_swap hprod_int]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only; rw [integral_const_mul]
  have htau0 : ∫ x : Space3, inner ℝ (u.1 (x - z)) (gradScalar φ x) = 0 := by
    have h1 := (tauH z u).2 φ hφ
    have hae : (fun x : Space3 => inner ℝ ((tauH z u).1 x) (gradScalar φ x)) =ᵐ[volume]
        fun x => inner ℝ (u.1 (x - z)) (gradScalar φ x) :=
      (tauL2_ae z u.1).mono fun x hx => by change inner ℝ ((tauL2 z u.1) x) (gradScalar φ x) = _; rw [hx]
    rw [← integral_congr_ae hae]; exact h1
  rw [htau0, mul_zero]; rfl

lemma rescaleCenterH_memLp (a r : ℝ) (hr : 0 < r) (x0 : Space3) (u : EnergySpace) :
    MemLp (fun y : Space3 => r ^ (1 - 2 * a) • (u.1 : Space3 → Space3) (x0 + r • y)) 2 volume := by
  have h1 : MemLp (fun z : Space3 => (u.1 : Space3 → Space3) (x0 + z)) 2 volume :=
    (Lp.memLp u.1).comp_measurePreserving (measurePreserving_add_left volume x0)
  have hqmp : QuasiMeasurePreserving (fun y : Space3 => r • y) volume volume :=
    ⟨(continuous_const_smul r).measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => by
      rw [Measure.map_apply (continuous_const_smul r).measurable hs]
      have hpre : (fun y : Space3 => r • y) ⁻¹' s = r⁻¹ • s := by
        ext y; simp only [Set.mem_preimage, Set.mem_smul_set]
        constructor
        · intro hy; exact ⟨r • y, hy, by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩
        · rintro ⟨z, hz, rfl⟩; rwa [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      rw [hpre, Measure.addHaar_smul, h0, mul_zero]⟩
  have hmeas := h1.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  have hsq := ((memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).mp h1).comp_smul hr.ne'
  exact ((memLp_two_iff_integrable_sq_norm hmeas).mpr hsq).const_smul (r ^ (1 - 2 * a))

/-- Parabolic rescaling of an element `u ∈ EnergySpace` at scale `r > 0` around `x0`:
`z(y) = r^{1 - 2a} • u(x0 + r • y)` belongs to `EnergySpace`. -/
noncomputable def rescaleCenterH (a r : ℝ) (hr : 0 < r) (x0 : Space3) (u : EnergySpace) : EnergySpace := by
  have hmem := rescaleCenterH_memLp a r hr x0 u
  refine ⟨hmem.toLp _, fun φ hφ => ?_⟩
  have h1 : (fun y : Space3 => inner ℝ ((hmem.toLp _) y) (gradScalar φ y)) =ᵐ[volume]
      fun y => r ^ (1 - 2 * a) * inner ℝ (u.1 (x0 + r • y)) (gradScalar φ y) :=
    hmem.coeFn_toLp.mono fun y hy => by dsimp only; rw [hy, real_inner_smul_left]
  rw [integral_congr_ae h1, integral_const_mul]
  let ψ : Space3 → ℝ := fun x => φ (r⁻¹ • (x - x0))
  have hψ_sm : ContDiff ℝ ∞ ψ :=
    hφ.1.comp ((r⁻¹ • ContinuousLinearMap.id ℝ Space3).contDiff.comp (contDiff_id.sub contDiff_const))
  have hψ_supp : HasCompactSupport ψ := by
    let hm : Homeomorph Space3 Space3 :=
      (Homeomorph.subRight x0).trans (Homeomorph.smul (isUnit_iff_ne_zero.mpr (inv_ne_zero hr.ne')).unit)
    exact hφ.2.comp_homeomorph hm
  have hgrad_eq : ∀ x : Space3, gradScalar φ (r⁻¹ • (x - x0)) = r • gradScalar ψ x := by
    intro x; ext i
    have hfd : fderiv ℝ ψ x = r⁻¹ • fderiv ℝ φ (r⁻¹ • (x - x0)) := by
      have hd1 : DifferentiableAt ℝ φ (r⁻¹ • (x - x0)) := hφ.1.differentiable (by simp) _
      have hd2 : HasFDerivAt (fun z : Space3 => r⁻¹ • (z - x0)) (r⁻¹ • ContinuousLinearMap.id ℝ Space3) x :=
        ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x0).const_smul r⁻¹
      have hc := (hd1.hasFDerivAt.comp x hd2).fderiv
      change fderiv ℝ (φ ∘ fun z : Space3 => r⁻¹ • (z - x0)) x = _
      rw [hc]; apply ContinuousLinearMap.ext; intro v; simp
    change fderiv ℝ φ (r⁻¹ • (x - x0)) (basis3 i) = r * (fderiv ℝ ψ x) (basis3 i)
    rw [hfd]
    change fderiv ℝ φ (r⁻¹ • (x - x0)) (basis3 i) = r * (r⁻¹ * fderiv ℝ φ (r⁻¹ • (x - x0)) (basis3 i))
    rw [mul_inv_cancel_left₀ hr.ne']
  have hchg : ∫ y : Space3, inner ℝ (u.1 (x0 + r • y)) (gradScalar φ y) =
      r ^ (-(3 : ℝ)) * ∫ x : Space3, inner ℝ (u.1 x) (gradScalar φ (r⁻¹ • (x - x0))) := by
    have hfun : (fun y : Space3 => inner ℝ (u.1 (x0 + r • y)) (gradScalar φ y)) =
        fun y => inner ℝ (u.1 (x0 + r • y)) (gradScalar φ (r⁻¹ • ((x0 + r • y) - x0))) := by
      ext y; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [hfun, space3_smul_integral r hr (fun z => inner ℝ (u.1 (x0 + z)) (gradScalar φ (r⁻¹ • ((x0 + z) - x0)))),
      smul_eq_mul]
    congr 1
    exact integral_add_left_eq_self (fun x => inner ℝ (u.1 x) (gradScalar φ (r⁻¹ • (x - x0)))) x0
  rw [hchg]
  simp_rw [hgrad_eq, real_inner_smul_right, integral_const_mul, u.2 ψ ⟨hψ_sm, hψ_supp⟩]
  ring

lemma rescaleCenterH_ae (a r : ℝ) (hr : 0 < r) (x0 : Space3) (u : EnergySpace) :
    ((rescaleCenterH a r hr x0 u).1 : Space3 → Space3) =ᵐ[volume]
      fun y => r ^ (1 - 2 * a) • (u.1 : Space3 → Space3) (x0 + r • y) :=
  (rescaleCenterH_memLp a r hr x0 u).coeFn_toLp

lemma rescaleCenterH_norm_sq (a r : ℝ) (hr : 0 < r) (x0 : Space3) (u : EnergySpace) :
    ‖rescaleCenterH a r hr x0 u‖ ^ 2 = r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) * ‖u‖ ^ 2 := by
  rw [energySpace_norm_sq_eq', energySpace_norm_sq_eq']
  have hae : (fun y : Space3 => ‖(rescaleCenterH a r hr x0 u).1 y‖ ^ 2) =ᵐ[volume]
      fun y => (r ^ (1 - 2 * a)) ^ 2 * ‖u.1 (x0 + r • y)‖ ^ 2 :=
    (rescaleCenterH_ae a r hr x0 u).mono fun y hy => by
      dsimp only; rw [hy, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _), mul_pow]
  rw [integral_congr_ae hae, integral_const_mul,
    space3_smul_integral r hr (fun z => ‖u.1 (x0 + z)‖ ^ 2), smul_eq_mul,
    integral_add_left_eq_self (fun x => ‖u.1 x‖ ^ 2) x0]
  have hpow : (r ^ (1 - 2 * a)) ^ 2 * r ^ (-(3 : ℝ)) = r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) := by
    rw [← Real.rpow_natCast (r ^ _) 2, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    congr 1; norm_num; ring
  calc (r ^ (1 - 2 * a)) ^ 2 * (r ^ (-(3 : ℝ)) * ∫ x : Space3, ‖u.1 x‖ ^ 2)
      = ((r ^ (1 - 2 * a)) ^ 2 * r ^ (-(3 : ℝ))) * ∫ x : Space3, ‖u.1 x‖ ^ 2 := by ring
    _ = r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) * ∫ x : Space3, ‖u.1 x‖ ^ 2 := by rw [hpow]

set_option maxHeartbeats 600000 in
/-- Strong local `L²` convergence of rescaled initial data `z_j(σ_j) → z_σ` on every ball `B_R(0)`:
- `z_σ = 0` when `σ = 0`,
- `z_σ(y) = σ^{a - 1/2} (sp.embed f_lim).1 (y / √σ)` when `σ > 0`. -/
lemma rescaled_initial_trace_strong
    {c : CIJPProfileData} {a : ℝ} (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4)
    (sp : SpectralSplitAt c a) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (g : EnergySpace)
    (i0 : Fin m) (hg0 : CenteredBound g (cfg.centers i0))
    {ε r : ℕ → ℝ} {f : ℕ → Fin m → sp.F} {w0 : ℕ → EnergySpace}
    {σ : ℝ} {f_lim : sp.F}
    (hε_pos : ∀ j, 0 < ε j) (hr_pos : ∀ j, 0 < r j)
    (hε_le_r2 : ∀ j, ε j ≤ (r j) ^ 2)
    (hr_tend : Filter.Tendsto r Filter.atTop (nhds 0))
    (hσ_tend : Filter.Tendsto (fun j => ε j / (r j) ^ 2) Filter.atTop (nhds σ))
    (hf_bd : ∀ j, ∀ k : Fin m, sp.lyapNorm (f j k) ≤ 2)
    (hf_tend : Filter.Tendsto (fun j => f j i0) Filter.atTop (nhds f_lim))
    (hw0 : ∀ j, ((w0 j).1 : Space3 → Space3) =ᵐ[volume] fun x =>
      mollify ker (ε j) g.1 x +
        ∑ k : Fin m, (ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k))) :
    let z_σ : Space3 → Space3 := fun y =>
      if _hσ : 0 < σ then σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y) else 0
    ∀ R : ℝ, 0 < R →
      Filter.Tendsto (fun j =>
        ∫ y in Metric.ball (0 : Space3) R,
          ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) - z_σ y‖ ^ 2)
        Filter.atTop (nhds 0) := by
  intro z_σ R hR
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have hd_pos : 0 < d := by dsimp [d]; linarith [c.lam_bounds.1, ha1]
  have hd_lt1 : d < 1 := by dsimp [d]; linarith
  have hσ_nn : 0 ≤ σ := ge_of_tendsto hσ_tend (Filter.Eventually.of_forall fun j => div_nonneg (hε_pos j).le (sq_nonneg _))
  have hε_tend : Filter.Tendsto ε Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hr_tend.pow 2)
      (Filter.Eventually.of_forall fun j => (hε_pos j).le) (Filter.Eventually.of_forall hε_le_r2)
  rcases hg0 with ⟨Cg, hCg⟩
  rcases lyapNorm_equiv sp with ⟨c1, _, hc1, _, hlyap_eq⟩
  -- Term 1: Background `r_j^{1-2a} (J_{ε_j} g)(x0 + r_j y)` vanishes in `L²(B_R(0))`!
  have hbg_tend : Filter.Tendsto (fun j =>
      ∫ y in Metric.ball (0 : Space3) R,
        ‖(r j) ^ (1 - 2 * a) • mollify ker (ε j) g.1 (cfg.centers i0 + r j • y)‖ ^ 2)
      Filter.atTop (nhds 0) := by
    have hev_small : ∀ᶠ j in Filter.atTop, r j * R + ε j ≤ 1 ∧ r j ≤ 1 := by
      have h1 : Filter.Tendsto (fun j => r j * R + ε j) Filter.atTop (nhds 0) := by
        simpa using (hr_tend.mul_const R).add hε_tend
      exact (h1.eventually (gt_mem_nhds zero_lt_one)).and (hr_tend.eventually (gt_mem_nhds zero_lt_one))
        |>.mono fun j hj => ⟨hj.1.le, hj.2.le⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun j => (max Cg 0) * (R + 1) ^ 3 * (r j) ^ (3 - 2 * d))
      ?_ (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
    · have hexp : 0 < 3 - 2 * d := by linarith
      have h0 : Filter.Tendsto (fun j => (r j) ^ (3 - 2 * d)) Filter.atTop (nhds 0) := by
        have h1 := ((Real.continuous_rpow_const hexp.le).tendsto 0).comp hr_tend
        change Filter.Tendsto (fun j => (r j) ^ (3 - 2 * d)) Filter.atTop (nhds ((0 : ℝ) ^ (3 - 2 * d))) at h1
        rwa [Real.zero_rpow hexp.ne'] at h1
      simpa using h0.const_mul ((max Cg 0) * (R + 1) ^ 3)
    · filter_upwards [hev_small] with j ⟨hrR1, hr1⟩
      have hrj : 0 < r j := hr_pos j
      have hεj : 0 < ε j := hε_pos j
      have hpt : (fun y : Space3 => ‖(r j) ^ (1 - 2 * a) • mollify ker (ε j) g.1 (cfg.centers i0 + r j • y)‖ ^ 2) =
          fun y => ((r j) ^ (1 - 2 * a)) ^ 2 * ‖mollify ker (ε j) g.1 (cfg.centers i0 + r j • y)‖ ^ 2 := by
        ext y; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hrj.le _), mul_pow]
      rw [hpt, integral_const_mul, integral_ball_rescale_eq hrj (cfg.centers i0) (fun x => ‖mollify ker (ε j) g.1 x‖ ^ 2), smul_eq_mul]
      have hpow : ((r j) ^ (1 - 2 * a)) ^ 2 * (r j) ^ (-(3 : ℝ)) = (r j) ^ (-(2 * d)) := by
        rw [← Real.rpow_natCast ((r j) ^ _) 2, ← Real.rpow_mul hrj.le, ← Real.rpow_add hrj]
        congr 1; dsimp [d]; norm_num; ring
      have hmoll_le := integral_ball_mollify_sq_le ker hεj (mul_pos hrj hR) (cfg.centers i0) (Lp.memLp g.1)
      have hrad_pos : 0 < r j * R + ε j := by positivity
      have hg_bd := hCg (r j * R + ε j) hrad_pos hrR1
      have hg_mul : ∫ x in Metric.ball (cfg.centers i0) (r j * R + ε j), ‖g.1 x‖ ^ 2 ≤
          max Cg 0 * (r j * R + ε j) ^ 3 := by
        have h1 : (r j * R + ε j) ^ (3 : ℝ) * ((r j * R + ε j) ^ (-(3 : ℝ)) *
            ∫ x in Metric.ball (cfg.centers i0) (r j * R + ε j), ‖g.1 x‖ ^ 2) ≤
            (r j * R + ε j) ^ (3 : ℝ) * Cg :=
          mul_le_mul_of_nonneg_left hg_bd (Real.rpow_nonneg hrad_pos.le _)
        rw [← mul_assoc, ← Real.rpow_add hrad_pos, add_neg_cancel, Real.rpow_zero, one_mul,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
        exact le_trans h1 (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      have hrad_le : r j * R + ε j ≤ (R + 1) * r j := by
        have hε_le_r : ε j ≤ r j := le_trans (hε_le_r2 j) (by nlinarith)
        nlinarith
      calc ((r j) ^ (1 - 2 * a)) ^ 2 * ((r j) ^ (-(3 : ℝ)) * ∫ x in Metric.ball (cfg.centers i0) (r j * R), ‖mollify ker (ε j) g.1 x‖ ^ 2)
          = (r j) ^ (-(2 * d)) * ∫ x in Metric.ball (cfg.centers i0) (r j * R), ‖mollify ker (ε j) g.1 x‖ ^ 2 := by rw [← mul_assoc, hpow]
        _ ≤ (r j) ^ (-(2 * d)) * (max Cg 0 * (r j * R + ε j) ^ 3) :=
            mul_le_mul_of_nonneg_left (le_trans hmoll_le hg_mul) (Real.rpow_nonneg hrj.le _)
        _ ≤ (r j) ^ (-(2 * d)) * (max Cg 0 * ((R + 1) * r j) ^ 3) := by
            have hcg_nn : 0 ≤ max Cg 0 := le_max_right _ _
            gcongr
        _ = (max Cg 0) * (R + 1) ^ 3 * (r j) ^ (3 - 2 * d) := by
            rw [mul_pow, ← Real.rpow_natCast (r j) 3]
            have hadd : (r j) ^ (-(2 * d)) * (r j) ^ ((3 : ℕ) : ℝ) = (r j) ^ (3 - 2 * d) := by
              rw [← Real.rpow_add hrj]; congr 1; norm_num; ring
            calc (r j) ^ (-(2 * d)) * (max Cg 0 * ((R + 1) ^ 3 * (r j) ^ ((3 : ℕ) : ℝ)))
                = max Cg 0 * (R + 1) ^ 3 * ((r j) ^ (-(2 * d)) * (r j) ^ ((3 : ℕ) : ℝ)) := by ring
              _ = _ := by rw [hadd]
  -- Term 2: Other centers `k ≠ i0` vanish in `L²(B_R(0))` by finite-dimensional tail tightness!
  have hother_tend : ∀ k : Fin m, k ≠ i0 →
      Filter.Tendsto (fun j =>
        ∫ y in Metric.ball (0 : Space3) R,
          ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i0 + r j • y - cfg.centers k)))‖ ^ 2)
        Filter.atTop (nhds 0) := by
    intro k hk
    have hne : cfg.centers i0 ≠ cfg.centers k := fun heq =>
      Set.disjoint_left.mp (cfg.disjoint_balls i0 k (Ne.symm hk))
        (Metric.mem_closedBall_self (cfg.radii_pos i0).le)
        (by rw [heq]; exact Metric.mem_closedBall_self (cfg.radii_pos k).le)
    let δ : ℝ := ‖cfg.centers i0 - cfg.centers k‖ / 2
    have hδ : 0 < δ := by positivity [norm_pos_iff.mpr (sub_ne_zero.mpr hne)]
    -- Uniform tail decay on the compact ball `{ v : sp.F | |v|_* ≤ 2 }` in finite-dimensional `sp.F`!
    -- For ANY `ρ > 0`, `∫_{‖z‖ ≥ ρ} ‖(sp.embed v).1 z‖² dz` tends to `0` uniformly in `|v|_* ≤ 2` as `ρ → ∞`!
    have htail_unif : ∀ η0 : ℝ, 0 < η0 → ∃ ρ0 : ℝ, 0 < ρ0 ∧
        ∀ v : sp.F, sp.lyapNorm v ≤ 2 →
          ∫ z in (Metric.ball (0 : Space3) ρ0)ᶜ, ‖(sp.embed v).1 z‖ ^ 2 < η0 := by
      intro η0 hη0
      -- Express `v = ∑ l, c_l • basis l` via `sp.proj.apply (sp.embed v).1 = v`!
      have hcoord_bd : ∀ l : Fin sp.proj.dim, ∃ Ml : ℝ, 0 ≤ Ml ∧
          ∀ v : sp.F, sp.lyapNorm v ≤ 2 → |∫ y : Space3, inner ℝ ((sp.embed v).1 y) (sp.proj.tests l y)| ≤ Ml := by
        intro l
        have ht_mem : MemLp (sp.proj.tests l) 2 volume :=
          (sp.proj.tests_solenoidal l).1.1.continuous.memLp_of_hasCompactSupport (sp.proj.tests_solenoidal l).1.2
        refine ⟨(2 / c1) * ‖ht_mem.toLp (sp.proj.tests l)‖, by positivity [norm_nonneg (ht_mem.toLp (sp.proj.tests l))], fun v hv => ?_⟩
        have hvn : ‖v‖ ≤ 2 / c1 := by rw [le_div_iff₀ hc1, mul_comm]; exact le_trans (hlyap_eq v).1 hv
        have heq : ∫ y : Space3, inner ℝ ((sp.embed v).1 y) (sp.proj.tests l y) =
            inner ℝ (sp.embed v).1 (ht_mem.toLp (sp.proj.tests l)) := by
          rw [L2.inner_def]; exact integral_congr_ae (ht_mem.coeFn_toLp.mono fun y hy => by dsimp only; rw [hy])
        rw [heq]
        calc |inner ℝ (sp.embed v).1 (ht_mem.toLp (sp.proj.tests l))|
            ≤ ‖(sp.embed v).1‖ * ‖ht_mem.toLp (sp.proj.tests l)‖ := abs_real_inner_le_norm _ _
          _ = ‖v‖ * ‖ht_mem.toLp (sp.proj.tests l)‖ := by rw [show ‖(sp.embed v).1‖ = ‖sp.embed v‖ from rfl, sp.embed.norm_map]
          _ ≤ (2 / c1) * ‖ht_mem.toLp (sp.proj.tests l)‖ := mul_le_mul_of_nonneg_right hvn (norm_nonneg _)
      choose Ml hMl_nn hMl using hcoord_bd
      by_cases hdim : sp.proj.dim = 0
      · refine ⟨1, zero_lt_one, fun v _ => ?_⟩
        have hv0 : v = 0 := by
          have h1 := compactTestProj_apply_embed sp.proj v
          rw [← h1]; unfold CompactTestProjection.apply
          simp [hdim]
        have hzero : ∫ z in (Metric.ball (0 : Space3) 1)ᶜ, ‖(sp.embed v).1 z‖ ^ 2 = 0 := by
          rw [hv0, map_zero]
          refine integral_eq_zero_of_ae ?_
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero Space3 2 (volume : Measure Space3))] with z hz
          change ‖((0 : L2Field) : Space3 → Space3) z‖ ^ 2 = 0
          rw [hz]; simp
        rw [hzero]; exact hη0
      · let Ddim : ℝ := sp.proj.dim
        have hDdim : 0 < Ddim := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdim)
        let Mmax : ℝ := ∑ l : Fin sp.proj.dim, Ml l + 1
        have hMmax : 0 < Mmax := by
          have : 0 ≤ ∑ l : Fin sp.proj.dim, Ml l := Finset.sum_nonneg fun l _ => hMl_nn l
          dsimp [Mmax]; linarith
        have htail_l : ∀ l : Fin sp.proj.dim, ∃ ρl : ℝ, 0 < ρl ∧
            ∫ z in (Metric.ball (0 : Space3) ρl)ᶜ, ‖(sp.embed (sp.proj.basis l)).1 z‖ ^ 2 < η0 / (Ddim ^ 2 * Mmax ^ 2) := by
          intro l
          have hint_l : Integrable (fun z : Space3 => ‖(sp.embed (sp.proj.basis l)).1 z‖ ^ 2) volume :=
            (memLp_two_iff_integrable_sq_norm (Lp.memLp (sp.embed (sp.proj.basis l)).1).aestronglyMeasurable).mp
              (Lp.memLp (sp.embed (sp.proj.basis l)).1)
          have hconv : Filter.Tendsto (fun n : ℕ =>
              ∫ z : Space3, Set.indicator (Metric.ball (0 : Space3) (n + 1 : ℝ))ᶜ (fun z => ‖(sp.embed (sp.proj.basis l)).1 z‖ ^ 2) z)
              Filter.atTop (nhds 0) := by
            have h0 : Filter.Tendsto (fun n : ℕ =>
                ∫ z : Space3, Set.indicator (Metric.ball (0 : Space3) (n + 1 : ℝ))ᶜ (fun z => ‖(sp.embed (sp.proj.basis l)).1 z‖ ^ 2) z)
                Filter.atTop (nhds (∫ _ : Space3, (0 : ℝ))) := by
              refine tendsto_integral_of_dominated_convergence (fun z => ‖(sp.embed (sp.proj.basis l)).1 z‖ ^ 2) ?_ hint_l ?_ ?_
              · exact fun n => hint_l.aestronglyMeasurable.indicator measurableSet_ball.compl
              · exact fun n => Filter.Eventually.of_forall fun z => by
                  rw [Real.norm_eq_abs]; by_cases hz : z ∈ (Metric.ball (0 : Space3) (n + 1 : ℝ))ᶜ <;> simp [Set.indicator, hz]
              · filter_upwards with z
                obtain ⟨N0, hN0⟩ := exists_nat_gt ‖z‖
                refine tendsto_const_nhds.congr' ?_
                filter_upwards [Filter.eventually_ge_atTop N0] with n hn
                have hnot : z ∉ (Metric.ball (0 : Space3) (n + 1 : ℝ))ᶜ := by
                  simp only [Set.mem_compl_iff, not_not, Metric.mem_ball, dist_zero_right]
                  have : (N0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
                  linarith
                simp [Set.indicator, hnot]
            simpa using h0
          rcases (hconv.eventually (gt_mem_nhds (by positivity : 0 < η0 / (Ddim ^ 2 * Mmax ^ 2)))).exists with ⟨n, hn⟩
          refine ⟨(n : ℝ) + 1, by positivity, ?_⟩
          rwa [integral_indicator measurableSet_ball.compl] at hn
        choose ρl hρl_pos hρl using htail_l
        let ρ0 : ℝ := ∑ l : Fin sp.proj.dim, ρl l + 1
        have hρ0_pos : 0 < ρ0 := by
          have : 0 ≤ ∑ l : Fin sp.proj.dim, ρl l := Finset.sum_nonneg fun l _ => (hρl_pos l).le
          dsimp [ρ0]; linarith
        refine ⟨ρ0, hρ0_pos, fun v hv => ?_⟩
        have hdecomp : sp.embed v = ∑ l : Fin sp.proj.dim,
            (∫ y : Space3, inner ℝ ((sp.embed v).1 y) (sp.proj.tests l y)) • sp.embed (sp.proj.basis l) := by
          have hv_eq := (compactTestProj_apply_embed sp.proj v).symm
          conv_lhs => rw [hv_eq]
          unfold CompactTestProjection.apply
          rw [map_sum]; refine Finset.sum_congr rfl fun l _ => by rw [map_smul]
        have hae_v : ((sp.embed v).1 : Space3 → Space3) =ᵐ[volume] fun z =>
            ∑ l : Fin sp.proj.dim, (∫ y : Space3, inner ℝ ((sp.embed v).1 y) (sp.proj.tests l y)) •
              (sp.embed (sp.proj.basis l)).1 z := by
          have h1 : (sp.embed v).1 = ∑ l : Fin sp.proj.dim,
              (∫ y : Space3, inner ℝ ((sp.embed v).1 y) (sp.proj.tests l y)) • (sp.embed (sp.proj.basis l)).1 := by
            have := congrArg Subtype.val hdecomp
            simpa using this
          conv_lhs => rw [h1]
          have hsum_ae : ∀ (s : Finset (Fin sp.proj.dim)) (F : Fin sp.proj.dim → L2Field),
              ((∑ l ∈ s, F l : L2Field) : Space3 → Space3) =ᵐ[volume] fun z => ∑ l ∈ s, (F l : Space3 → Space3) z := by
            intro s F; classical
            induction s using Finset.induction_on with
            | empty =>
              filter_upwards [Lp.coeFn_zero Space3 2 (volume : Measure Space3)] with z hz
              simp
            | insert l s hns ih =>
              rw [Finset.sum_insert hns]
              filter_upwards [Lp.coeFn_add (F l) (∑ i ∈ s, F i), ih] with z h1 h2
              rw [h1, Pi.add_apply, h2, Finset.sum_insert hns]
          have hsum_ae' := hsum_ae (Finset.univ : Finset (Fin sp.proj.dim))
            (fun l => (∫ y : Space3, inner ℝ ((sp.embed v).1 y) (sp.proj.tests l y)) • (sp.embed (sp.proj.basis l)).1)
          have hsmul_ae : ∀ᵐ z : Space3, ∀ l : Fin sp.proj.dim,
              (((∫ y : Space3, inner ℝ ((sp.embed v).1 y) (sp.proj.tests l y)) • (sp.embed (sp.proj.basis l)).1 : L2Field) : Space3 → Space3) z =
                (∫ y : Space3, inner ℝ ((sp.embed v).1 y) (sp.proj.tests l y)) • (sp.embed (sp.proj.basis l)).1 z :=
            ae_all_iff.mpr fun l => Lp.coeFn_smul _ _
          filter_upwards [hsum_ae', hsmul_ae] with z hz1 hz2
          rw [hz1]; exact Finset.sum_congr rfl fun l _ => hz2 l
        have hdom_int : IntegrableOn (fun z : Space3 =>
            Ddim * Mmax ^ 2 * ∑ l : Fin sp.proj.dim, ‖(sp.embed (sp.proj.basis l)).1 z‖ ^ 2)
            (Metric.ball (0 : Space3) ρ0)ᶜ :=
          (integrable_finsetSum _ fun l _ => ((memLp_two_iff_integrable_sq_norm (Lp.memLp (sp.embed (sp.proj.basis l)).1).aestronglyMeasurable).mp
            (Lp.memLp (sp.embed (sp.proj.basis l)).1)).integrableOn).const_mul _
        have hv_int : IntegrableOn (fun z : Space3 => ‖(sp.embed v).1 z‖ ^ 2) (Metric.ball (0 : Space3) ρ0)ᶜ :=
          ((memLp_two_iff_integrable_sq_norm (Lp.memLp (sp.embed v).1).aestronglyMeasurable).mp (Lp.memLp (sp.embed v).1)).integrableOn
        have hle_ae : ∀ᵐ z ∂(volume.restrict (Metric.ball (0 : Space3) ρ0)ᶜ),
            ‖(sp.embed v).1 z‖ ^ 2 ≤ Ddim * Mmax ^ 2 * ∑ l : Fin sp.proj.dim, ‖(sp.embed (sp.proj.basis l)).1 z‖ ^ 2 := by
          filter_upwards [ae_restrict_of_ae hae_v] with z hz
          rw [hz]
          have h1 : ‖∑ l : Fin sp.proj.dim, (∫ y : Space3, inner ℝ ((sp.embed v).1 y) (sp.proj.tests l y)) •
              (sp.embed (sp.proj.basis l)).1 z‖ ^ 2 ≤
              Ddim * ∑ l : Fin sp.proj.dim, ‖(∫ y : Space3, inner ℝ ((sp.embed v).1 y) (sp.proj.tests l y)) •
                (sp.embed (sp.proj.basis l)).1 z‖ ^ 2 := by
            have ha := pow_le_pow_left₀ (norm_nonneg _)
              (norm_sum_le (Finset.univ : Finset (Fin sp.proj.dim))
                (fun l => (∫ y : Space3, inner ℝ ((sp.embed v).1 y) (sp.proj.tests l y)) • (sp.embed (sp.proj.basis l)).1 z)) 2
            have hb := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin sp.proj.dim))
              (fun _ => (1 : ℝ))
              (fun l => ‖(∫ y : Space3, inner ℝ ((sp.embed v).1 y) (sp.proj.tests l y)) • (sp.embed (sp.proj.basis l)).1 z‖)
            have hb' : (∑ l : Fin sp.proj.dim, ‖(∫ y : Space3, inner ℝ ((sp.embed v).1 y) (sp.proj.tests l y)) •
                (sp.embed (sp.proj.basis l)).1 z‖) ^ 2 ≤
                Ddim * ∑ l : Fin sp.proj.dim, ‖(∫ y : Space3, inner ℝ ((sp.embed v).1 y) (sp.proj.tests l y)) •
                  (sp.embed (sp.proj.basis l)).1 z‖ ^ 2 := by simpa [Ddim] using hb
            exact le_trans ha hb'
          have h2 : ∑ l : Fin sp.proj.dim, ‖(∫ y : Space3, inner ℝ ((sp.embed v).1 y) (sp.proj.tests l y)) •
                (sp.embed (sp.proj.basis l)).1 z‖ ^ 2 ≤
              Mmax ^ 2 * ∑ l : Fin sp.proj.dim, ‖(sp.embed (sp.proj.basis l)).1 z‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun l _ => ?_
            rw [norm_smul, Real.norm_eq_abs, mul_pow]
            have hcl : |∫ y : Space3, inner ℝ ((sp.embed v).1 y) (sp.proj.tests l y)| ≤ Mmax :=
              le_trans (hMl l v hv) (le_trans (Finset.single_le_sum (f := Ml) (fun _ _ => hMl_nn _) (Finset.mem_univ l)) (by dsimp [Mmax]; linarith))
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hcl 2) (sq_nonneg _)
          calc _ ≤ Ddim * (Mmax ^ 2 * ∑ l : Fin sp.proj.dim, ‖(sp.embed (sp.proj.basis l)).1 z‖ ^ 2) :=
                le_trans h1 (mul_le_mul_of_nonneg_left h2 hDdim.le)
            _ = _ := by ring
        calc ∫ z in (Metric.ball (0 : Space3) ρ0)ᶜ, ‖(sp.embed v).1 z‖ ^ 2
            ≤ ∫ z in (Metric.ball (0 : Space3) ρ0)ᶜ, Ddim * Mmax ^ 2 * ∑ l : Fin sp.proj.dim, ‖(sp.embed (sp.proj.basis l)).1 z‖ ^ 2 :=
              integral_mono_ae hv_int hdom_int hle_ae
          _ = Ddim * Mmax ^ 2 * ∑ l : Fin sp.proj.dim, ∫ z in (Metric.ball (0 : Space3) ρ0)ᶜ, ‖(sp.embed (sp.proj.basis l)).1 z‖ ^ 2 := by
              rw [integral_const_mul, integral_finsetSum _ fun l _ =>
                ((memLp_two_iff_integrable_sq_norm (Lp.memLp (sp.embed (sp.proj.basis l)).1).aestronglyMeasurable).mp
                  (Lp.memLp (sp.embed (sp.proj.basis l)).1)).integrableOn]
          _ < Ddim * Mmax ^ 2 * ∑ _l : Fin sp.proj.dim, (η0 / (Ddim ^ 2 * Mmax ^ 2)) := by
              refine mul_lt_mul_of_pos_left ?_ (by positivity)
              refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hdim⟩⟩) fun l _ => ?_
              have hρ_le : ρl l ≤ ρ0 :=
                le_trans (Finset.single_le_sum (f := ρl) (fun _ _ => (hρl_pos _).le) (Finset.mem_univ l)) (by dsimp [ρ0]; linarith)
              have hsub : (Metric.ball (0 : Space3) ρ0)ᶜ ⊆ (Metric.ball (0 : Space3) (ρl l))ᶜ :=
                Set.compl_subset_compl.mpr (Metric.ball_subset_ball hρ_le)
              exact lt_of_le_of_lt (setIntegral_mono_set
                ((memLp_two_iff_integrable_sq_norm (Lp.memLp (sp.embed (sp.proj.basis l)).1).aestronglyMeasurable).mp
                  (Lp.memLp (sp.embed (sp.proj.basis l)).1)).integrableOn
                (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)) (hρl l)
          _ = η0 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              change Ddim * Mmax ^ 2 * (Ddim * (η0 / (Ddim ^ 2 * Mmax ^ 2))) = η0
              field_simp [hDdim.ne', hMmax.ne']
    rw [Metric.tendsto_nhds]
    intro η0 hη0
    rcases htail_unif η0 hη0 with ⟨ρ0, hρ0, htail_bd⟩
    have hev1 : ∀ᶠ j in Filter.atTop, r j * R < δ :=
      (by simpa using hr_tend.mul_const R : Filter.Tendsto (fun j => r j * R) Filter.atTop (nhds 0)).eventually (gt_mem_nhds hδ)
    have hsqrt_ε0 : Filter.Tendsto (fun j => Real.sqrt (ε j)) Filter.atTop (nhds 0) := by
      have h0 := (Real.continuous_sqrt.tendsto 0).comp hε_tend
      rwa [Real.sqrt_zero] at h0
    have hev2 : ∀ᶠ j in Filter.atTop, Real.sqrt (ε j) < δ / ρ0 :=
      hsqrt_ε0.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hev1, hev2] with j hj1 hj2
    have hrj : 0 < r j := hr_pos j
    have hεj : 0 < ε j := hε_pos j
    have hsqε : 0 < Real.sqrt (ε j) := Real.sqrt_pos.mpr hεj
    have hσj_le1 : ε j / (r j) ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hrj)).mpr (hε_le_r2 j)
    have hcoeff : ((r j) ^ (1 - 2 * a) * (ε j) ^ (a - (1 / 2 : ℝ))) ^ 2 * ((Real.sqrt (ε j)) ^ (3 : ℝ) * (r j) ^ (-(3 : ℝ))) =
        (ε j / (r j) ^ 2) ^ d := by
      have h1 : ((r j) ^ (1 - 2 * a)) ^ 2 * (r j) ^ (-(3 : ℝ)) = ((r j) ^ 2) ^ (-d) := by
        rw [← Real.rpow_natCast ((r j) ^ _) 2, ← Real.rpow_mul hrj.le, ← Real.rpow_add hrj,
          ← Real.rpow_natCast (r j) 2, ← Real.rpow_mul hrj.le]
        congr 1; dsimp [d]; norm_num; ring
      have h2 : ((ε j) ^ (a - (1 / 2 : ℝ))) ^ 2 * (Real.sqrt (ε j)) ^ (3 : ℝ) = (ε j) ^ d := by
        rw [← Real.rpow_natCast ((ε j) ^ _) 2, ← Real.rpow_mul hεj.le, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hεj.le, ← Real.rpow_add hεj]
        congr 1; dsimp [d]; norm_num; ring
      have h3 : (ε j / (r j) ^ 2) ^ d = (ε j) ^ d * ((r j) ^ 2) ^ (-d) := by
        rw [Real.div_rpow hεj.le (sq_nonneg (r j)), div_eq_mul_inv, Real.rpow_neg (sq_nonneg (r j))]
      rw [h3, mul_pow]
      calc ((r j) ^ (1 - 2 * a)) ^ 2 * ((ε j) ^ (a - (1 / 2 : ℝ))) ^ 2 * ((Real.sqrt (ε j)) ^ (3 : ℝ) * (r j) ^ (-(3 : ℝ)))
          = (((ε j) ^ (a - (1 / 2 : ℝ))) ^ 2 * (Real.sqrt (ε j)) ^ (3 : ℝ)) *
            (((r j) ^ (1 - 2 * a)) ^ 2 * (r j) ^ (-(3 : ℝ))) := by ring
        _ = (ε j) ^ d * ((r j) ^ 2) ^ (-d) := by rw [h1, h2]
    have hpt : (fun y : Space3 =>
        ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i0 + r j • y - cfg.centers k)))‖ ^ 2) =
        fun y => ((r j) ^ (1 - 2 * a) * (ε j) ^ (a - (1 / 2 : ℝ))) ^ 2 *
          ‖(sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i0 - cfg.centers k + r j • y))‖ ^ 2 := by
      ext y; rw [smul_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hrj.le _) (Real.rpow_nonneg hεj.le _)), mul_pow]
      congr 3; abel_nf
    let Bimg : Set Space3 := Metric.ball ((Real.sqrt (ε j))⁻¹ • (cfg.centers i0 - cfg.centers k)) ((r j / Real.sqrt (ε j)) * R)
    have hBimg_sub : Bimg ⊆ (Metric.ball (0 : Space3) ρ0)ᶜ := by
      intro z hz
      simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
      have hz_d : ‖z - (Real.sqrt (ε j))⁻¹ • (cfg.centers i0 - cfg.centers k)‖ < (r j / Real.sqrt (ε j)) * R := by
        simpa [Bimg, Metric.mem_ball, dist_eq_norm] using hz
      have htri : ‖(Real.sqrt (ε j))⁻¹ • (cfg.centers i0 - cfg.centers k)‖ ≤
          ‖z‖ + ‖z - (Real.sqrt (ε j))⁻¹ • (cfg.centers i0 - cfg.centers k)‖ := by
        calc _ = ‖z - (z - (Real.sqrt (ε j))⁻¹ • (cfg.centers i0 - cfg.centers k))‖ := by abel_nf
          _ ≤ ‖z‖ + ‖z - (Real.sqrt (ε j))⁻¹ • (cfg.centers i0 - cfg.centers k)‖ := norm_sub_le _ _
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqε.le)] at htri
      have hnum : 2 * δ = ‖cfg.centers i0 - cfg.centers k‖ := by dsimp [δ]; ring
      rw [← hnum] at htri
      have h1 : ρ0 * Real.sqrt (ε j) < δ := by rwa [lt_div_iff₀ hρ0, mul_comm] at hj2
      have h2 : (Real.sqrt (ε j))⁻¹ * (2 * δ) - (r j / Real.sqrt (ε j)) * R = (2 * δ - r j * R) / Real.sqrt (ε j) := by
        field_simp [hsqε.ne']
      have h3 : ρ0 < (2 * δ - r j * R) / Real.sqrt (ε j) := by
        rw [lt_div_iff₀ hsqε]; linarith
      linarith
    have hval_le : ∫ y in Metric.ball (0 : Space3) R,
          ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i0 + r j • y - cfg.centers k)))‖ ^ 2 ≤
        (ε j / (r j) ^ 2) ^ d * ∫ z in (Metric.ball (0 : Space3) ρ0)ᶜ, ‖(sp.embed (f j k)).1 z‖ ^ 2 := by
      rw [hpt, integral_const_mul]
      have hchg : ∫ y in Metric.ball (0 : Space3) R,
            ‖(sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i0 - cfg.centers k + r j • y))‖ ^ 2 =
          ((Real.sqrt (ε j)) ^ (3 : ℝ) * (r j) ^ (-(3 : ℝ))) *
            ∫ z in Bimg, ‖(sp.embed (f j k)).1 z‖ ^ 2 := by
        have h1 := integral_ball_rescale_eq (R := R) hrj (cfg.centers i0 - cfg.centers k)
          (fun x => ‖(sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • x)‖ ^ 2)
        rw [h1, smul_eq_mul]
        have hind : (fun x : Space3 => Set.indicator (Metric.ball (cfg.centers i0 - cfg.centers k) (r j * R))
            (fun u => ‖(sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • u)‖ ^ 2) x) =
            fun x => Set.indicator Bimg (fun z => ‖(sp.embed (f j k)).1 z‖ ^ 2) ((Real.sqrt (ε j))⁻¹ • x) := by
          ext x
          have hiff : x ∈ Metric.ball (cfg.centers i0 - cfg.centers k) (r j * R) ↔ (Real.sqrt (ε j))⁻¹ • x ∈ Bimg := by
            simp only [Bimg, Metric.mem_ball, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqε.le)]
            rw [div_mul_eq_mul_div, div_eq_inv_mul, mul_lt_mul_iff_right₀ (inv_pos.mpr hsqε)]
          by_cases hx : x ∈ Metric.ball (cfg.centers i0 - cfg.centers k) (r j * R)
          · simp [Set.indicator, hx, hiff.mp hx]
          · simp [Set.indicator, hx, mt hiff.mpr hx]
        rw [← integral_indicator measurableSet_ball, hind,
          space3_smul_integral (Real.sqrt (ε j))⁻¹ (inv_pos.mpr hsqε) (Set.indicator Bimg (fun z => ‖(sp.embed (f j k)).1 z‖ ^ 2)),
          smul_eq_mul, Real.inv_rpow hsqε.le, Real.rpow_neg hsqε.le, inv_inv, integral_indicator measurableSet_ball]
        ring
      rw [hchg, ← mul_assoc, hcoeff]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (div_nonneg hεj.le (sq_nonneg _)) _)
      exact setIntegral_mono_set
        ((memLp_two_iff_integrable_sq_norm (Lp.memLp (sp.embed (f j k)).1).aestronglyMeasurable).mp
          (Lp.memLp (sp.embed (f j k)).1)).integrableOn
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hBimg_sub)
    have hσd_le1 : (ε j / (r j) ^ 2) ^ d ≤ 1 := Real.rpow_le_one (div_nonneg hεj.le (sq_nonneg _)) hσj_le1 hd_pos.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    have htail_j := htail_bd (f j k) (hf_bd j k)
    have hnn_int : 0 ≤ ∫ z in (Metric.ball (0 : Space3) ρ0)ᶜ, ‖(sp.embed (f j k)).1 z‖ ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    calc _ ≤ (ε j / (r j) ^ 2) ^ d * ∫ z in (Metric.ball (0 : Space3) ρ0)ᶜ, ‖(sp.embed (f j k)).1 z‖ ^ 2 := hval_le
      _ ≤ 1 * ∫ z in (Metric.ball (0 : Space3) ρ0)ᶜ, ‖(sp.embed (f j k)).1 z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hσd_le1 hnn_int
      _ < η0 := by linarith
  -- Term 3: Main center `k = i0` converges globally in `L²(ℝ³)` to `z_σ`!
  have hmain_tend : Filter.Tendsto (fun j =>
      ∫ y in Metric.ball (0 : Space3) R,
        ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j i0)).1 ((Real.sqrt (ε j))⁻¹ • (r j • y))) - z_σ y‖ ^ 2)
      Filter.atTop (nhds 0) := by
    by_cases hσ : 0 < σ
    · -- `σ > 0`: `σ_j → σ > 0` and `f_j i0 → f_lim`, so `σ_j^{a - 1/2} (sp.embed f_j)(· / √σ_j) → z_σ` strongly in `L²(ℝ³)`!
      have hσ_le1 : σ ≤ 1 := le_of_tendsto hσ_tend (Filter.Eventually.of_forall fun j => (div_le_one (sq_pos_of_pos (hr_pos j))).mpr (hε_le_r2 j))
      have happrox_Cc : ∀ η0 : ℝ, 0 < η0 → ∃ φ : Space3 → Space3, Continuous φ ∧ HasCompactSupport φ ∧
          ∫ z : Space3, ‖(sp.embed f_lim).1 z - φ z‖ ^ 2 < η0 := by
        intro η0 hη0
        let ε0 : ℝ := Real.sqrt (η0 / 2)
        have hε0 : 0 < ε0 := Real.sqrt_pos.mpr (by positivity)
        rcases (Lp.memLp (sp.embed f_lim).1).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
          (ENNReal.ofReal_pos.mpr hε0).ne' with ⟨φ, hφ_supp, hφ_err, hφ_cont, hφ_mem⟩
        refine ⟨φ, hφ_cont, hφ_supp, ?_⟩
        let dLp : L2Field := (sp.embed f_lim).1 - hφ_mem.toLp φ
        have hd_norm : ‖dLp‖ ≤ ε0 := by
          rw [Lp.norm_def]
          have hae : (dLp : Space3 → Space3) =ᵐ[volume] (sp.embed f_lim).1 - φ := by
            filter_upwards [Lp.coeFn_sub (sp.embed f_lim).1 (hφ_mem.toLp φ), hφ_mem.coeFn_toLp] with z hz1 hz2
            rw [hz1, Pi.sub_apply, hz2]; rfl
          rw [eLpNorm_congr_ae hae]
          exact ENNReal.toReal_le_of_le_ofReal hε0.le hφ_err
        have hsq_eq : ∫ z : Space3, ‖(sp.embed f_lim).1 z - φ z‖ ^ 2 = ‖dLp‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (sp.embed f_lim).1 (hφ_mem.toLp φ), hφ_mem.coeFn_toLp] with z hz1 hz2
          rw [hz1, Pi.sub_apply, hz2, real_inner_self_eq_norm_sq]
        rw [hsq_eq]
        have hle : ‖dLp‖ ^ 2 ≤ ε0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd_norm 2
        rw [Real.sq_sqrt (by positivity : 0 ≤ η0 / 2)] at hle
        linarith
      rw [Metric.tendsto_nhds]; intro η0 hη0
      rcases happrox_Cc (η0 / 20) (by positivity) with ⟨φ, hφ_c, hφ_s, hφ_err⟩
      -- Uniform convergence of `s_j^{a - 1/2} φ(· / √s_j) → σ^{a - 1/2} φ(· / √σ)` on `B_R(0)`!
      have hφ_conv : Filter.Tendsto (fun j =>
          ∫ y in Metric.ball (0 : Space3) R,
            ‖(ε j / (r j) ^ 2) ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt (ε j / (r j) ^ 2))⁻¹ • y) -
              σ ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt σ)⁻¹ • y)‖ ^ 2)
          Filter.atTop (nhds 0) := by
        rcases hφ_s.isCompact.exists_bound_of_continuousOn hφ_c.continuousOn with ⟨Mφ, hMφ⟩
        have hφ_bd : ∀ z : Space3, ‖φ z‖ ≤ max Mφ 0 := fun z => by
          by_cases hz : z ∈ tsupport φ
          · exact le_trans (hMφ z hz) (le_max_left _ _)
          · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]; exact le_max_right _ _
        have hdom_bd : ∀ᶠ j in Filter.atTop, (σ / 2) ≤ ε j / (r j) ^ 2 :=
          hσ_tend.eventually (lt_mem_nhds (by linarith : σ / 2 < σ)) |>.mono fun j hj => hj.le
        have h0 : Filter.Tendsto (fun j =>
            ∫ y in Metric.ball (0 : Space3) R,
              ‖(ε j / (r j) ^ 2) ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt (ε j / (r j) ^ 2))⁻¹ • y) -
                σ ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt σ)⁻¹ • y)‖ ^ 2)
            Filter.atTop (nhds (∫ _ in Metric.ball (0 : Space3) R, (0 : ℝ))) := by
          let Cdom : ℝ := (2 * (σ / 2) ^ (a - (1 / 2 : ℝ)) * max Mφ 0) ^ 2
          have hdom_int : IntegrableOn (fun _ : Space3 => Cdom) (Metric.ball (0 : Space3) R) :=
            integrableOn_const_lt_top Cdom measure_ball_lt_top
          refine tendsto_integral_filter_of_dominated_convergence (fun _ => Cdom) ?_ ?_ hdom_int ?_
          · refine Filter.Eventually.of_forall fun j => ?_
            have hc1 : Continuous (fun y : Space3 => (ε j / (r j) ^ 2) ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt (ε j / (r j) ^ 2))⁻¹ • y)) :=
              (hφ_c.comp (continuous_const_smul (Real.sqrt (ε j / (r j) ^ 2))⁻¹)).const_smul ((ε j / (r j) ^ 2) ^ (a - (1 / 2 : ℝ)))
            have hc2 : Continuous (fun y : Space3 => σ ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt σ)⁻¹ • y)) :=
              (hφ_c.comp (continuous_const_smul (Real.sqrt σ)⁻¹)).const_smul (σ ^ (a - (1 / 2 : ℝ)))
            exact ((hc1.sub hc2).norm.pow 2).aestronglyMeasurable
          · filter_upwards [hdom_bd] with j hj
            filter_upwards with y
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hpow_le : (ε j / (r j) ^ 2) ^ (a - (1 / 2 : ℝ)) ≤ (σ / 2) ^ (a - (1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hj (by linarith)
            have hσ_le : σ ^ (a - (1 / 2 : ℝ)) ≤ (σ / 2) ^ (a - (1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
            have htri : ‖(ε j / (r j) ^ 2) ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt (ε j / (r j) ^ 2))⁻¹ • y) -
                σ ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt σ)⁻¹ • y)‖ ≤ 2 * (σ / 2) ^ (a - (1 / 2 : ℝ)) * max Mφ 0 := by
              calc _ ≤ ‖(ε j / (r j) ^ 2) ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt (ε j / (r j) ^ 2))⁻¹ • y)‖ +
                      ‖σ ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt σ)⁻¹ • y)‖ := norm_sub_le _ _
                _ = (ε j / (r j) ^ 2) ^ (a - (1 / 2 : ℝ)) * ‖φ ((Real.sqrt (ε j / (r j) ^ 2))⁻¹ • y)‖ +
                      σ ^ (a - (1 / 2 : ℝ)) * ‖φ ((Real.sqrt σ)⁻¹ • y)‖ := by
                    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (hε_pos j).le (sq_nonneg _)) _),
                      Real.norm_of_nonneg (Real.rpow_nonneg hσ.le _)]
                _ ≤ (σ / 2) ^ (a - (1 / 2 : ℝ)) * max Mφ 0 + (σ / 2) ^ (a - (1 / 2 : ℝ)) * max Mφ 0 :=
                    add_le_add
                      (mul_le_mul hpow_le (hφ_bd _) (norm_nonneg _) (Real.rpow_nonneg (by positivity) _))
                      (mul_le_mul hσ_le (hφ_bd _) (norm_nonneg _) (Real.rpow_nonneg (by positivity) _))
                _ = 2 * (σ / 2) ^ (a - (1 / 2 : ℝ)) * max Mφ 0 := by ring
            exact pow_le_pow_left₀ (norm_nonneg _) htri 2
          · filter_upwards with y
            have h1 : Filter.Tendsto (fun j => (ε j / (r j) ^ 2) ^ (a - (1 / 2 : ℝ))) Filter.atTop (nhds (σ ^ (a - (1 / 2 : ℝ)))) :=
              hσ_tend.rpow_const (Or.inl hσ.ne')
            have h2 : Filter.Tendsto (fun j => (Real.sqrt (ε j / (r j) ^ 2))⁻¹) Filter.atTop (nhds ((Real.sqrt σ)⁻¹)) :=
              ((Real.continuous_sqrt.tendsto σ).comp hσ_tend).inv₀ (Real.sqrt_pos.mpr hσ).ne'
            have h3 : Filter.Tendsto (fun j => (ε j / (r j) ^ 2) ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt (ε j / (r j) ^ 2))⁻¹ • y))
                Filter.atTop (nhds (σ ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt σ)⁻¹ • y))) :=
              h1.smul ((hφ_c.tendsto _).comp (h2.smul tendsto_const_nhds))
            have h4 : Filter.Tendsto (fun j => ‖(ε j / (r j) ^ 2) ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt (ε j / (r j) ^ 2))⁻¹ • y) -
                σ ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt σ)⁻¹ • y)‖ ^ 2)
                Filter.atTop (nhds (‖σ ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt σ)⁻¹ • y) - σ ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt σ)⁻¹ • y)‖ ^ 2)) :=
              (h3.sub tendsto_const_nhds).norm.pow 2
            simpa using h4
        simpa using h0
      have hf_diff : ∀ᶠ j in Filter.atTop, ‖f j i0 - f_lim‖ ^ 2 < η0 / 20 := by
        have h0 : Filter.Tendsto (fun j => ‖f j i0 - f_lim‖ ^ 2) Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun j => ‖f j i0 - f_lim‖ ^ 2) Filter.atTop (nhds (‖f_lim - f_lim‖ ^ 2)) :=
            (hf_tend.sub tendsto_const_nhds).norm.pow 2
          simpa using h1
        exact h0.eventually (gt_mem_nhds (by positivity))
      filter_upwards [hφ_conv.eventually (gt_mem_nhds (by positivity : 0 < η0 / 20)), hf_diff] with j hj_φ hj_f
      have hrj : 0 < r j := hr_pos j
      have hεj : 0 < ε j := hε_pos j
      have hσj : 0 < ε j / (r j) ^ 2 := div_pos hεj (sq_pos_of_pos hrj)
      have hσj_le1 : ε j / (r j) ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hrj)).mpr (hε_le_r2 j)
      have hsqσ : Real.sqrt (ε j / (r j) ^ 2) = Real.sqrt (ε j) / r j := by
        rw [Real.sqrt_div hεj.le, Real.sqrt_sq hrj.le]
      have harg : ∀ y : Space3, (Real.sqrt (ε j))⁻¹ • (r j • y) = (Real.sqrt (ε j / (r j) ^ 2))⁻¹ • y := fun y => by
        rw [hsqσ, inv_div, div_eq_mul_inv, smul_smul]; congr 1; ring
      have hcoeff : (r j) ^ (1 - 2 * a) * (ε j) ^ (a - (1 / 2 : ℝ)) = (ε j / (r j) ^ 2) ^ (a - (1 / 2 : ℝ)) := by
        rw [Real.div_rpow hεj.le (sq_nonneg (r j)), ← Real.rpow_natCast (r j) 2,
          ← Real.rpow_mul hrj.le, eq_div_iff (Real.rpow_pos_of_pos hrj _).ne',
          mul_comm ((r j) ^ (1 - 2 * a)), mul_assoc, ← Real.rpow_add hrj]
        have h0 : 1 - 2 * a + ((2 : ℕ) : ℝ) * (a - (1 / 2 : ℝ)) = 0 := by norm_num; ring
        rw [h0, Real.rpow_zero, mul_one]
      -- Helper scaling norm identity: `∫ ‖s^{a-1/2} w(y/√s)‖² = s^d ∫ ‖w‖²`!
      have hsc_id : ∀ (s : ℝ) (_hs : 0 < s) (w : Space3 → Space3),
          ∫ y : Space3, ‖s ^ (a - (1 / 2 : ℝ)) • w ((Real.sqrt s)⁻¹ • y)‖ ^ 2 = s ^ d * ∫ z : Space3, ‖w z‖ ^ 2 := by
        intro s hs w
        have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
        have hpt : (fun y : Space3 => ‖s ^ (a - (1 / 2 : ℝ)) • w ((Real.sqrt s)⁻¹ • y)‖ ^ 2) =
            fun y => (s ^ (a - (1 / 2 : ℝ))) ^ 2 * ‖w ((Real.sqrt s)⁻¹ • y)‖ ^ 2 := by
          ext y; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.le _), mul_pow]
        rw [hpt, integral_const_mul, space3_smul_integral (Real.sqrt s)⁻¹ (inv_pos.mpr hss) (fun z => ‖w z‖ ^ 2),
          smul_eq_mul, Real.inv_rpow hss.le, Real.rpow_neg hss.le, inv_inv]
        have hpow : (s ^ (a - (1 / 2 : ℝ))) ^ 2 * (Real.sqrt s) ^ (3 : ℝ) = s ^ d := by
          rw [← Real.rpow_natCast (s ^ _) 2, ← Real.rpow_mul hs.le, Real.sqrt_eq_rpow,
            ← Real.rpow_mul hs.le, ← Real.rpow_add hs]; congr 1; dsimp [d]; norm_num; ring
        calc _ = ((s ^ (a - (1 / 2 : ℝ))) ^ 2 * (Real.sqrt s) ^ (3 : ℝ)) * ∫ z : Space3, ‖w z‖ ^ 2 := by ring
          _ = s ^ d * ∫ z : Space3, ‖w z‖ ^ 2 := by rw [hpow]
      -- Split difference into 4 terms via `(a1 + a2 + a3 + a4)^2 ≤ 4 (a1^2 + a2^2 + a3^2 + a4^2)`!
      let σj := ε j / (r j) ^ 2
      have h4 : ∀ y : Space3,
          ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
              (sp.embed (f j i0)).1 ((Real.sqrt (ε j))⁻¹ • (r j • y))) - z_σ y‖ ^ 2 ≤
          4 * ‖σj ^ (a - (1 / 2 : ℝ)) • ((sp.embed (f j i0)).1 ((Real.sqrt σj)⁻¹ • y) - (sp.embed f_lim).1 ((Real.sqrt σj)⁻¹ • y))‖ ^ 2 +
          4 * ‖σj ^ (a - (1 / 2 : ℝ)) • ((sp.embed f_lim).1 ((Real.sqrt σj)⁻¹ • y) - φ ((Real.sqrt σj)⁻¹ • y))‖ ^ 2 +
          4 * ‖σj ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt σj)⁻¹ • y) - σ ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt σ)⁻¹ • y)‖ ^ 2 +
          4 * ‖σ ^ (a - (1 / 2 : ℝ)) • (φ ((Real.sqrt σ)⁻¹ • y) - (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y))‖ ^ 2 := by
        intro y
        have hlhs_eq : (r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
              (sp.embed (f j i0)).1 ((Real.sqrt (ε j))⁻¹ • (r j • y))) - z_σ y =
            σj ^ (a - (1 / 2 : ℝ)) • ((sp.embed (f j i0)).1 ((Real.sqrt σj)⁻¹ • y) - (sp.embed f_lim).1 ((Real.sqrt σj)⁻¹ • y)) +
            σj ^ (a - (1 / 2 : ℝ)) • ((sp.embed f_lim).1 ((Real.sqrt σj)⁻¹ • y) - φ ((Real.sqrt σj)⁻¹ • y)) +
            (σj ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt σj)⁻¹ • y) - σ ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt σ)⁻¹ • y)) +
            σ ^ (a - (1 / 2 : ℝ)) • (φ ((Real.sqrt σ)⁻¹ • y) - (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y)) := by
          simp only [z_σ, hσ, ↓reduceDIte, smul_smul, hcoeff, harg y, smul_sub]; abel
        rw [hlhs_eq]
        let v1 := σj ^ (a - (1 / 2 : ℝ)) • ((sp.embed (f j i0)).1 ((Real.sqrt σj)⁻¹ • y) - (sp.embed f_lim).1 ((Real.sqrt σj)⁻¹ • y))
        let v2 := σj ^ (a - (1 / 2 : ℝ)) • ((sp.embed f_lim).1 ((Real.sqrt σj)⁻¹ • y) - φ ((Real.sqrt σj)⁻¹ • y))
        let v3 := σj ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt σj)⁻¹ • y) - σ ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt σ)⁻¹ • y)
        let v4 := σ ^ (a - (1 / 2 : ℝ)) • (φ ((Real.sqrt σ)⁻¹ • y) - (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y))
        have htri : ‖v1 + v2 + v3 + v4‖ ≤ ‖v1‖ + ‖v2‖ + ‖v3‖ + ‖v4‖ := by
          have h1 := norm_add_le (v1 + v2 + v3) v4
          have h2 := norm_add_le (v1 + v2) v3
          have h3 := norm_add_le v1 v2
          linarith
        have hsq4 : ∀ a1 a2 a3 a4 : ℝ, (a1 + a2 + a3 + a4) ^ 2 ≤ 4 * a1 ^ 2 + 4 * a2 ^ 2 + 4 * a3 ^ 2 + 4 * a4 ^ 2 := by
          intro a1 a2 a3 a4
          nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a1 - a4),
            sq_nonneg (a2 - a3), sq_nonneg (a2 - a4), sq_nonneg (a3 - a4)]
        exact le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) (hsq4 _ _ _ _)
      have hφ_mem : MemLp φ 2 volume := hφ_c.memLp_of_hasCompactSupport hφ_s
      have hsc_int : ∀ (s : ℝ) (hs : 0 < s) (w : Space3 → Space3), MemLp w 2 volume →
          Integrable (fun y : Space3 => ‖s ^ (a - (1 / 2 : ℝ)) • w ((Real.sqrt s)⁻¹ • y)‖ ^ 2) volume := by
        intro s hs w hw
        have hpt : (fun y : Space3 => ‖s ^ (a - (1 / 2 : ℝ)) • w ((Real.sqrt s)⁻¹ • y)‖ ^ 2) =
            fun y => (s ^ (a - (1 / 2 : ℝ))) ^ 2 * ‖w ((Real.sqrt s)⁻¹ • y)‖ ^ 2 := by
          ext y; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.le _), mul_pow]
        rw [hpt]
        exact (((memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw).comp_smul
          (inv_ne_zero (Real.sqrt_pos.mpr hs).ne')).const_mul _
      have hm_diff1 : MemLp (fun z : Space3 => (sp.embed (f j i0)).1 z - (sp.embed f_lim).1 z) 2 volume :=
        (Lp.memLp (sp.embed (f j i0)).1).sub (Lp.memLp (sp.embed f_lim).1)
      have hm_diff2 : MemLp (fun z : Space3 => (sp.embed f_lim).1 z - φ z) 2 volume :=
        (Lp.memLp (sp.embed f_lim).1).sub hφ_mem
      have hm_diff4 : MemLp (fun z : Space3 => φ z - (sp.embed f_lim).1 z) 2 volume :=
        hφ_mem.sub (Lp.memLp (sp.embed f_lim).1)
      have hi1 := hsc_int σj hσj (fun z => (sp.embed (f j i0)).1 z - (sp.embed f_lim).1 z) hm_diff1
      have hi2 := hsc_int σj hσj (fun z => (sp.embed f_lim).1 z - φ z) hm_diff2
      have hi3 : IntegrableOn (fun y : Space3 =>
          ‖σj ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt σj)⁻¹ • y) - σ ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt σ)⁻¹ • y)‖ ^ 2)
          (Metric.ball (0 : Space3) R) := by
        have hc1 : Continuous (fun y : Space3 => σj ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt σj)⁻¹ • y)) :=
          (hφ_c.comp (continuous_const_smul (Real.sqrt σj)⁻¹)).const_smul (σj ^ (a - (1 / 2 : ℝ)))
        have hc2 : Continuous (fun y : Space3 => σ ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt σ)⁻¹ • y)) :=
          (hφ_c.comp (continuous_const_smul (Real.sqrt σ)⁻¹)).const_smul (σ ^ (a - (1 / 2 : ℝ)))
        exact (((hc1.sub hc2).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space3) R)).mono_set
          Metric.ball_subset_closedBall
      have hi4 := hsc_int σ hσ (fun z => φ z - (sp.embed f_lim).1 z) hm_diff4
      have hlhs_int : IntegrableOn (fun y : Space3 =>
          ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f j i0)).1 ((Real.sqrt (ε j))⁻¹ • (r j • y))) - z_σ y‖ ^ 2) (Metric.ball (0 : Space3) R) := by
        have h1 : MemLp (fun y : Space3 => σj ^ (a - (1 / 2 : ℝ)) • (sp.embed (f j i0)).1 ((Real.sqrt σj)⁻¹ • y)) 2 volume := by
          have hq : Integrable (fun y : Space3 => ‖σj ^ (a - (1 / 2 : ℝ)) • (sp.embed (f j i0)).1 ((Real.sqrt σj)⁻¹ • y)‖ ^ 2) volume :=
            hsc_int σj hσj _ (Lp.memLp (sp.embed (f j i0)).1)
          have hm : AEStronglyMeasurable (fun y : Space3 => σj ^ (a - (1 / 2 : ℝ)) • (sp.embed (f j i0)).1 ((Real.sqrt σj)⁻¹ • y)) volume :=
            ((Lp.memLp (sp.embed (f j i0)).1).aestronglyMeasurable.comp_quasiMeasurePreserving
              ⟨(continuous_const_smul (Real.sqrt σj)⁻¹).measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => by
                rw [Measure.map_apply (continuous_const_smul (Real.sqrt σj)⁻¹).measurable hs]
                have hpre : (fun y : Space3 => (Real.sqrt σj)⁻¹ • y) ⁻¹' s = (Real.sqrt σj) • s := by
                  ext y; simp only [Set.mem_preimage, Set.mem_smul_set]
                  constructor
                  · intro hy; exact ⟨_, hy, by rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hσj).ne', one_smul]⟩
                  · rintro ⟨z, hz, rfl⟩; rwa [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hσj).ne', one_smul]
                rw [hpre, Measure.addHaar_smul volume, h0, mul_zero]⟩).const_smul (σj ^ (a - (1 / 2 : ℝ)))
          exact (memLp_two_iff_integrable_sq_norm hm).mpr hq
        have h2 : MemLp z_σ 2 volume := by
          have hq := hsc_int σ hσ _ (Lp.memLp (sp.embed f_lim).1)
          have hm : AEStronglyMeasurable z_σ volume := by
            have heq : z_σ = fun y => σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y) := by
              ext y; simp [z_σ, hσ]
            rw [heq]
            exact ((Lp.memLp (sp.embed f_lim).1).aestronglyMeasurable.comp_quasiMeasurePreserving
              ⟨(continuous_const_smul (Real.sqrt σ)⁻¹).measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => by
                rw [Measure.map_apply (continuous_const_smul (Real.sqrt σ)⁻¹).measurable hs]
                have hpre : (fun y : Space3 => (Real.sqrt σ)⁻¹ • y) ⁻¹' s = (Real.sqrt σ) • s := by
                  ext y; simp only [Set.mem_preimage, Set.mem_smul_set]
                  constructor
                  · intro hy; exact ⟨_, hy, by rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hσ).ne', one_smul]⟩
                  · rintro ⟨z, hz, rfl⟩; rwa [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hσ).ne', one_smul]
                rw [hpre, Measure.addHaar_smul volume, h0, mul_zero]⟩).const_smul (σ ^ (a - (1 / 2 : ℝ)))
          exact (memLp_two_iff_integrable_sq_norm hm).mpr (by simpa [z_σ, hσ] using hq)
        have hrew : (fun y : Space3 => ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
              (sp.embed (f j i0)).1 ((Real.sqrt (ε j))⁻¹ • (r j • y))) - z_σ y‖ ^ 2) =
            fun y => ‖σj ^ (a - (1 / 2 : ℝ)) • (sp.embed (f j i0)).1 ((Real.sqrt σj)⁻¹ • y) - z_σ y‖ ^ 2 := by
          ext y; rw [smul_smul, hcoeff, harg y]
        rw [hrew]
        exact ((memLp_two_iff_integrable_sq_norm (h1.sub h2).aestronglyMeasurable).mp (h1.sub h2)).integrableOn
      have hi12 : IntegrableOn (fun y : Space3 =>
          4 * ‖σj ^ (a - (1 / 2 : ℝ)) • ((sp.embed (f j i0)).1 ((Real.sqrt σj)⁻¹ • y) - (sp.embed f_lim).1 ((Real.sqrt σj)⁻¹ • y))‖ ^ 2 +
          4 * ‖σj ^ (a - (1 / 2 : ℝ)) • ((sp.embed f_lim).1 ((Real.sqrt σj)⁻¹ • y) - φ ((Real.sqrt σj)⁻¹ • y))‖ ^ 2)
          (Metric.ball (0 : Space3) R) :=
        (hi1.integrableOn.const_mul 4).add (hi2.integrableOn.const_mul 4)
      have hi123 : IntegrableOn (fun y : Space3 =>
          4 * ‖σj ^ (a - (1 / 2 : ℝ)) • ((sp.embed (f j i0)).1 ((Real.sqrt σj)⁻¹ • y) - (sp.embed f_lim).1 ((Real.sqrt σj)⁻¹ • y))‖ ^ 2 +
          4 * ‖σj ^ (a - (1 / 2 : ℝ)) • ((sp.embed f_lim).1 ((Real.sqrt σj)⁻¹ • y) - φ ((Real.sqrt σj)⁻¹ • y))‖ ^ 2 +
          4 * ‖σj ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt σj)⁻¹ • y) - σ ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt σ)⁻¹ • y)‖ ^ 2)
          (Metric.ball (0 : Space3) R) :=
        hi12.add (hi3.const_mul 4)
      have hrhs_int : IntegrableOn (fun y : Space3 =>
          4 * ‖σj ^ (a - (1 / 2 : ℝ)) • ((sp.embed (f j i0)).1 ((Real.sqrt σj)⁻¹ • y) - (sp.embed f_lim).1 ((Real.sqrt σj)⁻¹ • y))‖ ^ 2 +
          4 * ‖σj ^ (a - (1 / 2 : ℝ)) • ((sp.embed f_lim).1 ((Real.sqrt σj)⁻¹ • y) - φ ((Real.sqrt σj)⁻¹ • y))‖ ^ 2 +
          4 * ‖σj ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt σj)⁻¹ • y) - σ ^ (a - (1 / 2 : ℝ)) • φ ((Real.sqrt σ)⁻¹ • y)‖ ^ 2 +
          4 * ‖σ ^ (a - (1 / 2 : ℝ)) • (φ ((Real.sqrt σ)⁻¹ • y) - (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y))‖ ^ 2)
          (Metric.ball (0 : Space3) R) :=
        hi123.add (hi4.integrableOn.const_mul 4)
      have h1_le : ∫ y in Metric.ball (0 : Space3) R,
          ‖σj ^ (a - (1 / 2 : ℝ)) • ((sp.embed (f j i0)).1 ((Real.sqrt σj)⁻¹ • y) - (sp.embed f_lim).1 ((Real.sqrt σj)⁻¹ • y))‖ ^ 2 < η0 / 20 := by
        have hle1 := setIntegral_le_integral hi1 (Filter.Eventually.of_forall fun _ => sq_nonneg _) (s := Metric.ball (0 : Space3) R)
        rw [hsc_id σj hσj (fun z => (sp.embed (f j i0)).1 z - (sp.embed f_lim).1 z)] at hle1
        have hfeq : ∫ z : Space3, ‖(sp.embed (f j i0)).1 z - (sp.embed f_lim).1 z‖ ^ 2 = ‖f j i0 - f_lim‖ ^ 2 := by
          rw [← sp.embed.norm_map, map_sub, energySpace_norm_sq_eq']
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (sp.embed (f j i0)).1 (sp.embed f_lim).1] with z hz
          rw [show ((sp.embed (f j i0) - sp.embed f_lim).1 : Space3 → Space3) z = (sp.embed (f j i0)).1 z - (sp.embed f_lim).1 z from hz]
        rw [hfeq] at hle1
        have hσd : σj ^ d ≤ 1 := Real.rpow_le_one hσj.le hσj_le1 hd_pos.le
        have h1 : σj ^ d * ‖f j i0 - f_lim‖ ^ 2 ≤ 1 * ‖f j i0 - f_lim‖ ^ 2 := mul_le_mul_of_nonneg_right hσd (sq_nonneg _)
        linarith
      have h2_le : ∫ y in Metric.ball (0 : Space3) R,
          ‖σj ^ (a - (1 / 2 : ℝ)) • ((sp.embed f_lim).1 ((Real.sqrt σj)⁻¹ • y) - φ ((Real.sqrt σj)⁻¹ • y))‖ ^ 2 < η0 / 20 := by
        have hle2 := setIntegral_le_integral hi2 (Filter.Eventually.of_forall fun _ => sq_nonneg _) (s := Metric.ball (0 : Space3) R)
        rw [hsc_id σj hσj (fun z => (sp.embed f_lim).1 z - φ z)] at hle2
        have hσd : σj ^ d ≤ 1 := Real.rpow_le_one hσj.le hσj_le1 hd_pos.le
        have h1 : σj ^ d * ∫ z : Space3, ‖(sp.embed f_lim).1 z - φ z‖ ^ 2 ≤ 1 * ∫ z : Space3, ‖(sp.embed f_lim).1 z - φ z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hσd (integral_nonneg fun _ => sq_nonneg _)
        linarith
      have h4_le : ∫ y in Metric.ball (0 : Space3) R,
          ‖σ ^ (a - (1 / 2 : ℝ)) • (φ ((Real.sqrt σ)⁻¹ • y) - (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y))‖ ^ 2 < η0 / 20 := by
        have hle4 := setIntegral_le_integral hi4 (Filter.Eventually.of_forall fun _ => sq_nonneg _) (s := Metric.ball (0 : Space3) R)
        rw [hsc_id σ hσ (fun z => φ z - (sp.embed f_lim).1 z)] at hle4
        have hsym : ∫ z : Space3, ‖φ z - (sp.embed f_lim).1 z‖ ^ 2 = ∫ z : Space3, ‖(sp.embed f_lim).1 z - φ z‖ ^ 2 := by
          congr 1; ext z; rw [norm_sub_rev]
        rw [hsym] at hle4
        have hσd : σ ^ d ≤ 1 := Real.rpow_le_one hσ.le hσ_le1 hd_pos.le
        have h1 : σ ^ d * ∫ z : Space3, ‖(sp.embed f_lim).1 z - φ z‖ ^ 2 ≤ 1 * ∫ z : Space3, ‖(sp.embed f_lim).1 z - φ z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hσd (integral_nonneg fun _ => sq_nonneg _)
        linarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      have hmono := setIntegral_mono_on hlhs_int hrhs_int measurableSet_ball fun y _ => h4 y
      rw [integral_add hi123 (hi4.integrableOn.const_mul 4),
        integral_add hi12 (hi3.const_mul 4),
        integral_add (hi1.integrableOn.const_mul 4) (hi2.integrableOn.const_mul 4),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hmono
      linarith
    · -- `σ = 0`: global `L²` norm squared is `σ_j^d ‖f_j i0‖² ≤ σ_j^d (2/c1)² → 0`!
      have hσ0 : σ = 0 := le_antisymm (not_lt.mp hσ) hσ_nn
      have hz0 : z_σ = 0 := by ext y; simp [z_σ, hσ]
      rw [hz0]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h := fun j => (ε j / (r j) ^ 2) ^ d * (2 / c1) ^ 2) ?_
        (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun j => ?_)
      · have h0 : Filter.Tendsto (fun j => (ε j / (r j) ^ 2) ^ d) Filter.atTop (nhds 0) := by
          have h1 := ((Real.continuous_rpow_const hd_pos.le).tendsto 0).comp (by rwa [hσ0] at hσ_tend)
          change Filter.Tendsto (fun j => (ε j / (r j) ^ 2) ^ d) Filter.atTop (nhds ((0 : ℝ) ^ d)) at h1
          rwa [Real.zero_rpow hd_pos.ne'] at h1
        simpa using h0.mul_const ((2 / c1) ^ 2)
      · have hrj : 0 < r j := hr_pos j
        have hεj : 0 < ε j := hε_pos j
        have hsqε : 0 < Real.sqrt (ε j) := Real.sqrt_pos.mpr hεj
        have hσj_pos : 0 < ε j / (r j) ^ 2 := div_pos hεj (sq_pos_of_pos hrj)
        have hsqσ : Real.sqrt (ε j / (r j) ^ 2) = Real.sqrt (ε j) / r j := by
          rw [Real.sqrt_div hεj.le, Real.sqrt_sq hrj.le]
        have harg : ∀ y : Space3, (Real.sqrt (ε j))⁻¹ • (r j • y) = (Real.sqrt (ε j / (r j) ^ 2))⁻¹ • y := fun y => by
          rw [hsqσ, inv_div, div_eq_mul_inv, smul_smul]; congr 1; ring
        have hcoeff : (r j) ^ (1 - 2 * a) * (ε j) ^ (a - (1 / 2 : ℝ)) = (ε j / (r j) ^ 2) ^ (a - (1 / 2 : ℝ)) := by
          rw [Real.div_rpow hεj.le (sq_nonneg (r j)), ← Real.rpow_natCast (r j) 2,
            ← Real.rpow_mul hrj.le, eq_div_iff (Real.rpow_pos_of_pos hrj _).ne',
            mul_comm ((r j) ^ (1 - 2 * a)), mul_assoc, ← Real.rpow_add hrj]
          have h0 : 1 - 2 * a + ((2 : ℕ) : ℝ) * (a - (1 / 2 : ℝ)) = 0 := by norm_num; ring
          rw [h0, Real.rpow_zero, mul_one]
        have hpt : ∀ y : Space3,
            ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
              (sp.embed (f j i0)).1 ((Real.sqrt (ε j))⁻¹ • (r j • y))) - (0 : Space3)‖ ^ 2 =
            ((ε j / (r j) ^ 2) ^ (a - (1 / 2 : ℝ))) ^ 2 *
              ‖(sp.embed (f j i0)).1 ((Real.sqrt (ε j / (r j) ^ 2))⁻¹ • y)‖ ^ 2 := fun y => by
          rw [sub_zero, smul_smul, hcoeff, harg y, norm_smul,
            Real.norm_of_nonneg (Real.rpow_nonneg hσj_pos.le _), mul_pow]
        simp_rw [Pi.zero_apply, hpt]
        have hint : Integrable (fun y : Space3 => ((ε j / (r j) ^ 2) ^ (a - (1 / 2 : ℝ))) ^ 2 *
            ‖(sp.embed (f j i0)).1 ((Real.sqrt (ε j / (r j) ^ 2))⁻¹ • y)‖ ^ 2) volume :=
          (((memLp_two_iff_integrable_sq_norm (Lp.memLp (sp.embed (f j i0)).1).aestronglyMeasurable).mp
            (Lp.memLp (sp.embed (f j i0)).1)).comp_smul (inv_ne_zero (Real.sqrt_pos.mpr hσj_pos).ne')).const_mul _
        calc ∫ y in Metric.ball (0 : Space3) R, _
            ≤ ∫ y : Space3, ((ε j / (r j) ^ 2) ^ (a - (1 / 2 : ℝ))) ^ 2 *
                ‖(sp.embed (f j i0)).1 ((Real.sqrt (ε j / (r j) ^ 2))⁻¹ • y)‖ ^ 2 :=
              setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ => by positivity)
          _ = (ε j / (r j) ^ 2) ^ d * ‖f j i0‖ ^ 2 := by
              rw [integral_const_mul,
                space3_smul_integral (Real.sqrt (ε j / (r j) ^ 2))⁻¹ (inv_pos.mpr (Real.sqrt_pos.mpr hσj_pos))
                  (fun z => ‖(sp.embed (f j i0)).1 z‖ ^ 2), smul_eq_mul,
                Real.inv_rpow (Real.sqrt_nonneg _), Real.rpow_neg (Real.sqrt_nonneg _), inv_inv,
                ← energySpace_norm_sq_eq' (sp.embed (f j i0)), sp.embed.norm_map]
              have hpow : ((ε j / (r j) ^ 2) ^ (a - (1 / 2 : ℝ))) ^ 2 * (Real.sqrt (ε j / (r j) ^ 2)) ^ (3 : ℝ) =
                  (ε j / (r j) ^ 2) ^ d := by
                rw [← Real.rpow_natCast ((ε j / (r j) ^ 2) ^ _) 2, ← Real.rpow_mul hσj_pos.le,
                  Real.sqrt_eq_rpow, ← Real.rpow_mul hσj_pos.le, ← Real.rpow_add hσj_pos]
                congr 1; dsimp [d]; norm_num; ring
              calc _ = (((ε j / (r j) ^ 2) ^ (a - (1 / 2 : ℝ))) ^ 2 * (Real.sqrt (ε j / (r j) ^ 2)) ^ (3 : ℝ)) * ‖f j i0‖ ^ 2 := by ring
                _ = _ := by rw [hpow]
          _ ≤ (ε j / (r j) ^ 2) ^ d * (2 / c1) ^ 2 := by
              have hfn : ‖f j i0‖ ≤ 2 / c1 := by rw [le_div_iff₀ hc1, mul_comm]; exact le_trans (hlyap_eq (f j i0)).1 (hf_bd j i0)
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hfn 2) (Real.rpow_nonneg hσj_pos.le _)
  -- Combine Terms 1, 2, 3 via triangle inequality on `B_R(0)`!
  have hsum_other : Filter.Tendsto (fun j =>
      ∑ k ∈ Finset.univ.erase i0,
        ∫ y in Metric.ball (0 : Space3) R,
          ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i0 + r j • y - cfg.centers k)))‖ ^ 2)
      Filter.atTop (nhds 0) := by
    have h0 := tendsto_finsetSum (Finset.univ.erase i0) fun k hk => hother_tend k (Finset.ne_of_mem_erase hk)
    simpa using h0
  let Ccomb : ℝ := 3 * (m : ℝ) + 3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun j =>
      3 * (∫ y in Metric.ball (0 : Space3) R,
        ‖(r j) ^ (1 - 2 * a) • mollify ker (ε j) g.1 (cfg.centers i0 + r j • y)‖ ^ 2) +
      3 * (∫ y in Metric.ball (0 : Space3) R,
        ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j i0)).1 ((Real.sqrt (ε j))⁻¹ • (r j • y))) - z_σ y‖ ^ 2) +
      3 * (m : ℝ) * ∑ k ∈ Finset.univ.erase i0,
        ∫ y in Metric.ball (0 : Space3) R,
          ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i0 + r j • y - cfg.centers k)))‖ ^ 2)
    ?_ (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall fun j => ?_)
  · simpa using ((hbg_tend.const_mul 3).add (hmain_tend.const_mul 3)).add (hsum_other.const_mul (3 * (m : ℝ)))
  · have hrj : 0 < r j := hr_pos j
    have hεj : 0 < ε j := hε_pos j
    have hqmp : QuasiMeasurePreserving (fun y : Space3 => cfg.centers i0 + r j • y) volume volume := by
      have hm_aff : Measurable (fun y : Space3 => cfg.centers i0 + r j • y) :=
        (continuous_const.add (continuous_const_smul (r j))).measurable
      refine ⟨hm_aff, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
      rw [Measure.map_apply hm_aff hs]
      have hpre : (fun y : Space3 => cfg.centers i0 + r j • y) ⁻¹' s =
          (r j)⁻¹ • ((fun x : Space3 => cfg.centers i0 + x) ⁻¹' s) := by
        ext y; simp only [Set.mem_preimage, Set.mem_smul_set]
        constructor
        · intro hy; exact ⟨r j • y, hy, by rw [smul_smul, inv_mul_cancel₀ hrj.ne', one_smul]⟩
        · rintro ⟨z, hz, rfl⟩; rwa [smul_smul, mul_inv_cancel₀ hrj.ne', one_smul]
      rw [hpre, Measure.addHaar_smul volume, (measurePreserving_add_left volume (cfg.centers i0)).measure_preimage hs.nullMeasurableSet, h0, mul_zero]
    have hw0_ae_y : ∀ᵐ y : Space3,
        (r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) - z_σ y =
        (r j) ^ (1 - 2 * a) • mollify ker (ε j) g.1 (cfg.centers i0 + r j • y) +
        ((r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j i0)).1 ((Real.sqrt (ε j))⁻¹ • (r j • y))) - z_σ y) +
        ∑ k ∈ Finset.univ.erase i0,
          (r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i0 + r j • y - cfg.centers k))) := by
      filter_upwards [hqmp.ae_eq_comp (hw0 j)] with y hy
      dsimp only [Function.comp_apply] at hy
      rw [hy, smul_add, Finset.smul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), add_sub_cancel_left]
      abel
    have hbg_int : IntegrableOn (fun y : Space3 =>
        ‖(r j) ^ (1 - 2 * a) • mollify ker (ε j) g.1 (cfg.centers i0 + r j • y)‖ ^ 2) (Metric.ball (0 : Space3) R) := by
      have hm := (integral_mollify_sq_le ker hεj (Lp.memLp g.1)).1
      have h1 : Integrable (fun y : Space3 => ‖mollify ker (ε j) g.1 (cfg.centers i0 + r j • y)‖ ^ 2) volume :=
        (((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm).comp_add_left (cfg.centers i0)).comp_smul hrj.ne'
      have hpt : (fun y : Space3 => ‖(r j) ^ (1 - 2 * a) • mollify ker (ε j) g.1 (cfg.centers i0 + r j • y)‖ ^ 2) =
          fun y => ((r j) ^ (1 - 2 * a)) ^ 2 * ‖mollify ker (ε j) g.1 (cfg.centers i0 + r j • y)‖ ^ 2 := by
        ext y; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hrj.le _), mul_pow]
      rw [hpt]; exact (h1.const_mul _).integrableOn
    have hfk_int : ∀ k : Fin m, IntegrableOn (fun y : Space3 =>
        ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i0 + r j • y - cfg.centers k)))‖ ^ 2)
        (Metric.ball (0 : Space3) R) := by
      intro k
      have h1 : Integrable (fun z : Space3 => ‖(sp.embed (f j k)).1 z‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm (Lp.memLp (sp.embed (f j k)).1).aestronglyMeasurable).mp (Lp.memLp (sp.embed (f j k)).1)
      have h2 : Integrable (fun y : Space3 => ‖(sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i0 + r j • y - cfg.centers k))‖ ^ 2) volume := by
        have h3 := ((h1.comp_smul (inv_ne_zero (Real.sqrt_pos.mpr hεj).ne')).comp_sub_right (cfg.centers k)).comp_add_left (cfg.centers i0)
        exact h3.comp_smul hrj.ne'
      have hpt : (fun y : Space3 => ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i0 + r j • y - cfg.centers k)))‖ ^ 2) =
          fun y => ((r j) ^ (1 - 2 * a) * (ε j) ^ (a - (1 / 2 : ℝ))) ^ 2 *
            ‖(sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i0 + r j • y - cfg.centers k))‖ ^ 2 := by
        ext y; rw [smul_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hrj.le _) (Real.rpow_nonneg hεj.le _)), mul_pow]
      rw [hpt]; exact (h2.const_mul _).integrableOn
    have hzσ_mem : MemLp z_σ 2 volume := by
      by_cases hσ : 0 < σ
      · have heq : z_σ = fun y => σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y) := by ext y; simp [z_σ, hσ]
        rw [heq]
        have hm : AEStronglyMeasurable (fun y : Space3 => σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y)) volume :=
          ((Lp.memLp (sp.embed f_lim).1).aestronglyMeasurable.comp_quasiMeasurePreserving
            ⟨(continuous_const_smul (Real.sqrt σ)⁻¹).measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => by
              rw [Measure.map_apply (continuous_const_smul (Real.sqrt σ)⁻¹).measurable hs]
              have hpre : (fun y : Space3 => (Real.sqrt σ)⁻¹ • y) ⁻¹' s = (Real.sqrt σ) • s := by
                ext y; simp only [Set.mem_preimage, Set.mem_smul_set]
                constructor
                · intro hy; exact ⟨_, hy, by rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hσ).ne', one_smul]⟩
                · rintro ⟨z, hz, rfl⟩; rwa [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hσ).ne', one_smul]
              rw [hpre, Measure.addHaar_smul volume, h0, mul_zero]⟩).const_smul (σ ^ (a - (1 / 2 : ℝ)))
        refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
        have hpt : (fun y : Space3 => ‖σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y)‖ ^ 2) =
            fun y => (σ ^ (a - (1 / 2 : ℝ))) ^ 2 * ‖(sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y)‖ ^ 2 := by
          ext y; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hσ.le _), mul_pow]
        rw [hpt]
        exact (((memLp_two_iff_integrable_sq_norm (Lp.memLp (sp.embed f_lim).1).aestronglyMeasurable).mp
          (Lp.memLp (sp.embed f_lim).1)).comp_smul (inv_ne_zero (Real.sqrt_pos.mpr hσ).ne')).const_mul _
      · have heq : z_σ = 0 := by ext y; simp [z_σ, hσ]
        rw [heq]; exact MemLp.zero
    have hmain_int : IntegrableOn (fun y : Space3 =>
        ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j i0)).1 ((Real.sqrt (ε j))⁻¹ • (r j • y))) - z_σ y‖ ^ 2) (Metric.ball (0 : Space3) R) := by
      have h1 : IntegrableOn (fun y : Space3 =>
          ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f j i0)).1 ((Real.sqrt (ε j))⁻¹ • (r j • y)))‖ ^ 2) (Metric.ball (0 : Space3) R) := by
        simpa [add_sub_cancel_left] using hfk_int i0
      have h2 : IntegrableOn (fun y : Space3 => ‖z_σ y‖ ^ 2) (Metric.ball (0 : Space3) R) :=
        ((memLp_two_iff_integrable_sq_norm hzσ_mem.aestronglyMeasurable).mp hzσ_mem).integrableOn
      have hm1 : AEStronglyMeasurable (fun y : Space3 => (r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j i0)).1 ((Real.sqrt (ε j))⁻¹ • (r j • y)))) (volume.restrict (Metric.ball (0 : Space3) R)) := by
        have hqmp2 : QuasiMeasurePreserving (fun y : Space3 => (Real.sqrt (ε j))⁻¹ • (r j • y)) volume volume := by
          have heq : (fun y : Space3 => (Real.sqrt (ε j))⁻¹ • (r j • y)) = fun y => ((Real.sqrt (ε j))⁻¹ * r j) • y := by
            ext y; rw [smul_smul]
          rw [heq]
          have hc_pos : 0 < (Real.sqrt (ε j))⁻¹ * r j := mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hεj)) hrj
          refine ⟨(continuous_const_smul _).measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
          rw [Measure.map_apply (continuous_const_smul _).measurable hs]
          have hpre : (fun y : Space3 => ((Real.sqrt (ε j))⁻¹ * r j) • y) ⁻¹' s = ((Real.sqrt (ε j))⁻¹ * r j)⁻¹ • s := by
            ext y; simp only [Set.mem_preimage, Set.mem_smul_set]
            constructor
            · intro hy; exact ⟨_, hy, by rw [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]⟩
            · rintro ⟨z, hz, rfl⟩; rwa [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
          rw [hpre, Measure.addHaar_smul volume, h0, mul_zero]
        exact ((((Lp.memLp (sp.embed (f j i0)).1).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp2).const_smul
          ((ε j) ^ (a - (1 / 2 : ℝ)))).const_smul ((r j) ^ (1 - 2 * a))).restrict
      refine ((h1.const_mul 2).add (h2.const_mul 2)).mono' ((hm1.sub hzσ_mem.aestronglyMeasurable.restrict).norm.pow 2) ?_
      filter_upwards with y
      change ‖_‖ ≤ 2 * _ + 2 * _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have ht := norm_sub_le ((r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j i0)).1 ((Real.sqrt (ε j))⁻¹ • (r j • y)))) (z_σ y)
      nlinarith [sq_nonneg (‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j i0)).1 ((Real.sqrt (ε j))⁻¹ • (r j • y)))‖ - ‖z_σ y‖),
        norm_nonneg ((r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j i0)).1 ((Real.sqrt (ε j))⁻¹ • (r j • y)))), norm_nonneg (z_σ y),
        norm_nonneg ((r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j i0)).1 ((Real.sqrt (ε j))⁻¹ • (r j • y))) - z_σ y)]
    have hlhs_int : IntegrableOn (fun y : Space3 =>
        ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) - z_σ y‖ ^ 2) (Metric.ball (0 : Space3) R) := by
      have hwj_mem : MemLp (fun y : Space3 => (r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y)) 2 volume := by
        have hm : AEStronglyMeasurable (fun y : Space3 => (r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y)) volume :=
          ((Lp.memLp (w0 j).1).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).const_smul ((r j) ^ (1 - 2 * a))
        refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
        have hpt : (fun y : Space3 => ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y)‖ ^ 2) =
            fun y => ((r j) ^ (1 - 2 * a)) ^ 2 * ‖(w0 j).1 (cfg.centers i0 + r j • y)‖ ^ 2 := by
          ext y; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hrj.le _), mul_pow]
        rw [hpt]
        exact ((((memLp_two_iff_integrable_sq_norm (Lp.memLp (w0 j).1).aestronglyMeasurable).mp
          (Lp.memLp (w0 j).1)).comp_add_left (cfg.centers i0)).comp_smul hrj.ne').const_mul _
      exact ((memLp_two_iff_integrable_sq_norm (hwj_mem.sub hzσ_mem).aestronglyMeasurable).mp (hwj_mem.sub hzσ_mem)).integrableOn
    have hrhs12_int : IntegrableOn (fun y : Space3 =>
        3 * ‖(r j) ^ (1 - 2 * a) • mollify ker (ε j) g.1 (cfg.centers i0 + r j • y)‖ ^ 2 +
        3 * ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j i0)).1 ((Real.sqrt (ε j))⁻¹ • (r j • y))) - z_σ y‖ ^ 2)
        (Metric.ball (0 : Space3) R) :=
      (hbg_int.const_mul 3).add (hmain_int.const_mul 3)
    have hrhs3_int : IntegrableOn (fun y : Space3 =>
        3 * (m : ℝ) * ∑ k ∈ Finset.univ.erase i0,
          ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i0 + r j • y - cfg.centers k)))‖ ^ 2)
        (Metric.ball (0 : Space3) R) :=
      (integrable_finsetSum _ fun k _ => hfk_int k).const_mul (3 * (m : ℝ))
    have hrhs_int : IntegrableOn (fun y : Space3 =>
        3 * ‖(r j) ^ (1 - 2 * a) • mollify ker (ε j) g.1 (cfg.centers i0 + r j • y)‖ ^ 2 +
        3 * ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j i0)).1 ((Real.sqrt (ε j))⁻¹ • (r j • y))) - z_σ y‖ ^ 2 +
        3 * (m : ℝ) * ∑ k ∈ Finset.univ.erase i0,
          ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i0 + r j • y - cfg.centers k)))‖ ^ 2)
        (Metric.ball (0 : Space3) R) :=
      hrhs12_int.add hrhs3_int
    have hle_ae : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : Space3) R)),
        ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) - z_σ y‖ ^ 2 ≤
        3 * ‖(r j) ^ (1 - 2 * a) • mollify ker (ε j) g.1 (cfg.centers i0 + r j • y)‖ ^ 2 +
        3 * ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j i0)).1 ((Real.sqrt (ε j))⁻¹ • (r j • y))) - z_σ y‖ ^ 2 +
        3 * (m : ℝ) * ∑ k ∈ Finset.univ.erase i0,
          ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i0 + r j • y - cfg.centers k)))‖ ^ 2 := by
      filter_upwards [ae_restrict_of_ae hw0_ae_y] with y hy
      rw [hy]
      let u1 := (r j) ^ (1 - 2 * a) • mollify ker (ε j) g.1 (cfg.centers i0 + r j • y)
      let u2 := (r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f j i0)).1 ((Real.sqrt (ε j))⁻¹ • (r j • y))) - z_σ y
      let u3 := ∑ k ∈ Finset.univ.erase i0,
            (r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
              (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i0 + r j • y - cfg.centers k)))
      have ht : ‖u1 + u2 + u3‖ ≤ ‖u1‖ + ‖u2‖ + ‖u3‖ := by
        have h1 := norm_add_le (u1 + u2) u3
        have h2 := norm_add_le u1 u2
        linarith
      have hsq3 : ∀ a1 a2 a3 : ℝ, (a1 + a2 + a3) ^ 2 ≤ 3 * a1 ^ 2 + 3 * a2 ^ 2 + 3 * a3 ^ 2 := fun a1 a2 a3 => by
        nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a2 - a3)]
      have h3 := le_trans (pow_le_pow_left₀ (norm_nonneg _) ht 2) (hsq3 _ _ _)
      have hsum_sq : ‖∑ k ∈ Finset.univ.erase i0,
            (r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
              (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i0 + r j • y - cfg.centers k)))‖ ^ 2 ≤
          (m : ℝ) * ∑ k ∈ Finset.univ.erase i0,
            ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
              (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i0 + r j • y - cfg.centers k)))‖ ^ 2 := by
        have ha := pow_le_pow_left₀ (norm_nonneg _)
          (norm_sum_le (Finset.univ.erase i0) (fun k =>
            (r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
              (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i0 + r j • y - cfg.centers k))))) 2
        have hb := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i0) (fun _ => (1 : ℝ))
          (fun k => ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i0 + r j • y - cfg.centers k)))‖)
        have hcard : ((Finset.univ.erase i0).card : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast le_trans (Finset.card_erase_le) (by simp)
        have h1 : (∑ k ∈ Finset.univ.erase i0, ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i0 + r j • y - cfg.centers k)))‖) ^ 2 ≤
            ((Finset.univ.erase i0).card : ℝ) * ∑ k ∈ Finset.univ.erase i0, ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
              (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i0 + r j • y - cfg.centers k)))‖ ^ 2 := by
          simpa using hb
        exact le_trans ha (le_trans h1 (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
      linarith
    calc ∫ y in Metric.ball (0 : Space3) R, ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) - z_σ y‖ ^ 2
        ≤ ∫ y in Metric.ball (0 : Space3) R,
            (3 * ‖(r j) ^ (1 - 2 * a) • mollify ker (ε j) g.1 (cfg.centers i0 + r j • y)‖ ^ 2 +
             3 * ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
               (sp.embed (f j i0)).1 ((Real.sqrt (ε j))⁻¹ • (r j • y))) - z_σ y‖ ^ 2 +
             3 * (m : ℝ) * ∑ k ∈ Finset.univ.erase i0,
               ‖(r j) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
                 (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i0 + r j • y - cfg.centers k)))‖ ^ 2) :=
          integral_mono_ae hlhs_int hrhs_int hle_ae
      _ = _ := by
          rw [integral_add hrhs12_int hrhs3_int,
            integral_add (hbg_int.const_mul 3) (hmain_int.const_mul 3),
            integral_const_mul, integral_const_mul, integral_const_mul,
            integral_finsetSum _ fun k _ => hfk_int k]

end NavierStokesPrevalence
