-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Analysis.Profile
public import NavierStokesPrevalence.Proofs.Section4PartBDeriv
public import NavierStokesPrevalence.Proofs.Section4PartBFormula
public import NavierStokesPrevalence.Proofs.Section4PartBEqui

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology

/-! ## Section 4 Part (b) — Step 3: Dyadic Far-Field Pressure Bounds and Uniform Equicontinuity -/

namespace Section4PartB

/-- Dyadic annular integrability and integral bound outside `B_{2 R}(0)`:
if `g ≥ 0` is measurable on `(B_{2 R})ᶜ` and its integral on each dyadic shell
`B_{2^{k+2} R} \ B_{2^{k+1} R}` is `≤ A * ρ^k` with `0 ≤ A` and `0 ≤ ρ < 1`,
then `g` is integrable on `(B_{2 R})ᶜ` with integral `≤ A / (1 - ρ)`. -/
lemma integrableOn_compl_ball_of_dyadic_shells {R A ρ : ℝ}
    (hR : 0 < R) (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {g : Space3 → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Metric.ball (0 : Space3) (2 * R))ᶜ))
    (hg_nn : ∀ y : Space3, 0 ≤ g y)
    (hshell : ∀ k : ℕ,
      IntegrableOn g (Metric.ball (0 : Space3) ((2 : ℝ) ^ (k + 2) * R) \ Metric.ball (0 : Space3) ((2 : ℝ) ^ (k + 1) * R)) ∧
      ∫ y in Metric.ball (0 : Space3) ((2 : ℝ) ^ (k + 2) * R) \ Metric.ball (0 : Space3) ((2 : ℝ) ^ (k + 1) * R), g y ≤ A * ρ ^ k) :
    IntegrableOn g (Metric.ball (0 : Space3) (2 * R))ᶜ ∧
    ∫ y in (Metric.ball (0 : Space3) (2 * R))ᶜ, g y ≤ A / (1 - ρ) := by
  let shell : ℕ → Set Space3 := fun k =>
    Metric.ball (0 : Space3) ((2 : ℝ) ^ (k + 2) * R) \ Metric.ball (0 : Space3) ((2 : ℝ) ^ (k + 1) * R)
  have hshell_meas : ∀ k : ℕ, MeasurableSet (shell k) := fun k => measurableSet_ball.diff measurableSet_ball
  have hshell_disj : Pairwise (Function.onFun Disjoint shell) := by
    intro k1 k2 hne
    wlog hlt : k1 < k2 generalizing k1 k2
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    change Disjoint (shell k1) (shell k2)
    rw [Set.disjoint_left]
    intro y hy1 hy2
    apply hy2.2
    have hpow : (2 : ℝ) ^ (k1 + 2) ≤ (2 : ℝ) ^ (k2 + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hpow hR.le) hy1.1
  have hunion : (Metric.ball (0 : Space3) (2 * R))ᶜ = ⋃ k : ℕ, shell k := by
    ext y
    constructor
    · intro hy
      have hy_ge : 2 * R ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy
      have hex : ∃ k : ℕ, ‖y‖ < (2 : ℝ) ^ (k + 2) * R := by
        obtain ⟨n, hn⟩ := exists_nat_gt (‖y‖ / R)
        refine ⟨n, ?_⟩
        have h1 : (n : ℝ) < (2 : ℝ) ^ (n + 2) := by
          have h2 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
          have h3 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        have hlt : ‖y‖ / R < (2 : ℝ) ^ (n + 2) := lt_trans hn h1
        rwa [div_lt_iff₀ hR] at hlt
      classical
      let k := Nat.find hex
      have hk_lt : ‖y‖ < (2 : ℝ) ^ (k + 2) * R := Nat.find_spec hex
      have hk_ge : (2 : ℝ) ^ (k + 1) * R ≤ ‖y‖ := by
        cases hkeq : k with
        | zero => simpa using hy_ge
        | succ m =>
            have hmin := Nat.find_min hex (m := m) (by omega)
            push Not at hmin; exact hmin
      exact Set.mem_iUnion.mpr ⟨k, by simpa [shell, Metric.mem_ball, dist_zero_right] using ⟨hk_lt, hk_ge⟩⟩
    · intro hy
      rcases Set.mem_iUnion.mp hy with ⟨k, hk⟩
      intro hmem
      apply hk.2
      have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        have h1 : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        simpa using h1
      exact Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hpow hR.le) hmem
  have hlint_eq : ∫⁻ y in (Metric.ball (0 : Space3) (2 * R))ᶜ, ENNReal.ofReal (g y) =
      ∑' k : ℕ, ∫⁻ y in shell k, ENNReal.ofReal (g y) := by
    rw [hunion, lintegral_iUnion hshell_meas hshell_disj]
  have hterm_le : ∀ k : ℕ, ∫⁻ y in shell k, ENNReal.ofReal (g y) ≤ ENNReal.ofReal (A * ρ ^ k) := fun k => by
    have h1 := (ofReal_integral_eq_lintegral_ofReal (hshell k).1 (Filter.Eventually.of_forall hg_nn)).symm
    dsimp only [shell]
    rw [h1]
    exact ENNReal.ofReal_le_ofReal (hshell k).2
  have hsum_geom : Summable (fun k : ℕ => A * ρ ^ k) := (summable_geometric_of_lt_one hρ0 hρ1).mul_left A
  have htsum_eq : ∑' k : ℕ, A * ρ ^ k = A / (1 - ρ) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]
  have hlint_le : ∫⁻ y in (Metric.ball (0 : Space3) (2 * R))ᶜ, ENNReal.ofReal (g y) ≤
      ENNReal.ofReal (A / (1 - ρ)) := by
    rw [hlint_eq, ← htsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hA (pow_nonneg hρ0 k)) hsum_geom]
    exact ENNReal.tsum_le_tsum hterm_le
  have hint : IntegrableOn g (Metric.ball (0 : Space3) (2 * R))ᶜ := by
    refine ⟨hg_meas, ?_⟩
    unfold HasFiniteIntegral
    have hcongr : ∫⁻ y in (Metric.ball (0 : Space3) (2 * R))ᶜ, ‖g y‖ₑ =
        ∫⁻ y in (Metric.ball (0 : Space3) (2 * R))ᶜ, ENNReal.ofReal (g y) :=
      lintegral_congr fun y => by rw [← ofReal_norm, Real.norm_of_nonneg (hg_nn y)]
    rw [hcongr]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have h1 := ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hg_nn)
  rw [← h1] at hlint_le
  have hnn : 0 ≤ A / (1 - ρ) := div_nonneg hA (by linarith)
  exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hlint_le

/-- Integral of `s^{-1/2}` over `(s1, s2)` for `0 ≤ s1 ≤ s2` is `≤ 2 √(s2 - s1)`. -/
lemma setIntegral_inv_sqrt_le {s1 s2 : ℝ} (h0 : 0 ≤ s1) (h12 : s1 ≤ s2) :
    IntegrableOn (fun s : ℝ => (Real.sqrt s)⁻¹) (Set.Ioo s1 s2) ∧
    ∫ s in Set.Ioo s1 s2, (Real.sqrt s)⁻¹ ≤ 2 * Real.sqrt (s2 - s1) := by
  have hint_pos : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∫ s in Set.Ioo a b, (Real.sqrt s)⁻¹ = 2 * (Real.sqrt b - Real.sqrt a) := by
    intro a b ha hab
    have hd : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun q => 2 * Real.sqrt q) (Real.sqrt s)⁻¹ s := by
      intro s hs
      rw [Set.uIcc_of_le hab] at hs
      have hs_pos : 0 < s := lt_of_lt_of_le ha hs.1
      have h1 := (Real.hasDerivAt_sqrt hs_pos.ne').const_mul 2
      convert h1 using 1; field_simp [(Real.sqrt_pos.mpr hs_pos).ne']
    have hc : ContinuousOn (fun s : ℝ => (Real.sqrt s)⁻¹) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact Real.continuous_sqrt.continuousOn.inv₀ fun s hs => (Real.sqrt_pos.mpr (lt_of_lt_of_le ha hs.1)).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at hftc
    linarith
  have hdiff_le : Real.sqrt s2 - Real.sqrt s1 ≤ Real.sqrt (s2 - s1) := by
    have hnn1 : 0 ≤ Real.sqrt s2 - Real.sqrt s1 := sub_nonneg.mpr (Real.sqrt_le_sqrt h12)
    have hnn2 : 0 ≤ Real.sqrt (s2 - s1) := Real.sqrt_nonneg _
    have hsq : (Real.sqrt s2 - Real.sqrt s1) ^ 2 ≤ (Real.sqrt (s2 - s1)) ^ 2 := by
      rw [Real.sq_sqrt (sub_nonneg.mpr h12)]
      have h1 : (Real.sqrt s2 - Real.sqrt s1) ^ 2 = s2 + s1 - 2 * (Real.sqrt s2 * Real.sqrt s1) := by
        rw [sub_sq, Real.sq_sqrt (le_trans h0 h12), Real.sq_sqrt h0]; ring
      have h2 : s1 ≤ Real.sqrt s2 * Real.sqrt s1 := by
        calc s1 = Real.sqrt s1 * Real.sqrt s1 := (Real.mul_self_sqrt h0).symm
          _ ≤ Real.sqrt s2 * Real.sqrt s1 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h12) (Real.sqrt_nonneg _)
      linarith
    nlinarith [sq_nonneg ((Real.sqrt s2 - Real.sqrt s1) - Real.sqrt (s2 - s1))]
  by_cases h1 : 0 < s1
  · have hc : ContinuousOn (fun s : ℝ => (Real.sqrt s)⁻¹) (Set.Icc s1 s2) :=
      Real.continuous_sqrt.continuousOn.inv₀ fun s hs => (Real.sqrt_pos.mpr (lt_of_lt_of_le h1 hs.1)).ne'
    refine ⟨hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self, ?_⟩
    rw [hint_pos s1 s2 h1 h12]; linarith
  · have hs1_0 : s1 = 0 := le_antisymm (not_lt.mp h1) h0
    subst hs1_0
    have hint_rpow : IntegrableOn (fun s : ℝ => s ^ (-(1 : ℝ) / 2)) (Set.Ioo 0 s2) :=
      (intervalIntegral.intervalIntegrable_rpow' (r := -(1 : ℝ) / 2) (by norm_num) (a := 0) (b := s2)).1.mono_set
        Set.Ioo_subset_Ioc_self
    have hcongr : Set.EqOn (fun s : ℝ => (Real.sqrt s)⁻¹) (fun s : ℝ => s ^ (-(1 : ℝ) / 2)) (Set.Ioo 0 s2) := by
      intro s hs; dsimp only; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs.1.le]; congr 1; ring
    have hint : IntegrableOn (fun s : ℝ => (Real.sqrt s)⁻¹) (Set.Ioo 0 s2) :=
      hint_rpow.congr_fun (fun s hs => (hcongr hs).symm) measurableSet_Ioo
    refine ⟨hint, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le h12,
      integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 : ℝ) / 2))]
    rw [show -(1 : ℝ) / 2 + 1 = (1 : ℝ) / 2 by ring, Real.zero_rpow (by norm_num), sub_zero,
      ← Real.sqrt_eq_rpow, sub_zero]
    ring_nf; linarith

/-- 1D / general finite-measure Hölder inequality with `p = 5/3, q = 5/2`:
`∫ x, f x ^ (3 / 5) ∂μ ≤ (μ Set.univ).toReal ^ (2 / 5) * (∫ x, f x ∂μ) ^ (3 / 5)` for `f ≥ 0` integrable. -/
lemma integral_rpow_three_fifths_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ) :
    ∫ x, (f x) ^ ((3 : ℝ) / 5) ∂μ ≤ (μ Set.univ).toReal ^ ((2 : ℝ) / 5) * (∫ x, f x ∂μ) ^ ((3 : ℝ) / 5) := by
  let V0 : ℝ := (μ Set.univ).toReal
  let I0 : ℝ := ∫ x, f x ∂μ
  have hV_nn : 0 ≤ V0 := ENNReal.toReal_nonneg
  have hI_nn : 0 ≤ I0 := integral_nonneg hf_nn
  change ∫ x, (f x) ^ ((3 : ℝ) / 5) ∂μ ≤ V0 ^ ((2 : ℝ) / 5) * I0 ^ ((3 : ℝ) / 5)
  by_cases hzero : V0 = 0 ∨ I0 = 0
  · rcases hzero with hV0 | hI0
    · have hμ0 : μ Set.univ = 0 := (ENNReal.toReal_eq_zero_iff _).mp hV0 |>.resolve_right (measure_ne_top μ _)
      have hμ_zero : μ = 0 := Measure.measure_univ_eq_zero.mp hμ0
      rw [hV0, Real.zero_rpow (by norm_num), zero_mul, hμ_zero, integral_zero_measure]
    · rw [hI0, Real.zero_rpow (by norm_num), mul_zero]
      have hae0 : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp hI0
      have hae_p : (fun x => (f x) ^ ((3 : ℝ) / 5)) =ᵐ[μ] fun _ => (0 : ℝ) := by
        filter_upwards [hae0] with x hx
        change f x = 0 at hx; simp [hx, Real.zero_rpow (by norm_num : ((3 : ℝ) / 5) ≠ 0)]
      rw [integral_congr_ae hae_p, integral_zero]
  · push Not at hzero
    have hV_pos : 0 < V0 := lt_of_le_of_ne hV_nn (Ne.symm hzero.1)
    have hI_pos : 0 < I0 := lt_of_le_of_ne hI_nn (Ne.symm hzero.2)
    let lam0 : ℝ := (I0 / V0) ^ ((3 : ℝ) / 5)
    have hlam_pos : 0 < lam0 := Real.rpow_pos_of_pos (div_pos hI_pos hV_pos) _
    have hyoung : ∀ x, (f x) ^ ((3 : ℝ) / 5) ≤ (3 / 5 : ℝ) * lam0 ^ (-(2 : ℝ) / 3) * f x + (2 / 5 : ℝ) * lam0 := by
      intro x
      have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := (3 : ℝ) / 5) (w₂ := (2 : ℝ) / 5)
        (p₁ := lam0 ^ (-(2 : ℝ) / 3) * f x) (p₂ := lam0)
        (by norm_num) (by norm_num) (mul_nonneg (Real.rpow_nonneg hlam_pos.le _) (hf_nn x)) hlam_pos.le (by norm_num)
      have hlhs : (lam0 ^ (-(2 : ℝ) / 3) * f x) ^ ((3 : ℝ) / 5) * lam0 ^ ((2 : ℝ) / 5) = (f x) ^ ((3 : ℝ) / 5) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hlam_pos.le _) (hf_nn x), ← Real.rpow_mul hlam_pos.le,
          show (-(2 : ℝ) / 3) * ((3 : ℝ) / 5) = -(2 : ℝ) / 5 by ring,
          mul_comm (lam0 ^ _), mul_assoc, ← Real.rpow_add hlam_pos,
          show -(2 : ℝ) / 5 + (2 : ℝ) / 5 = 0 by ring, Real.rpow_zero, mul_one]
      rw [hlhs] at hgm; linarith
    have hdom_int : Integrable (fun x => (3 / 5 : ℝ) * lam0 ^ (-(2 : ℝ) / 3) * f x + (2 / 5 : ℝ) * lam0) μ :=
      (hf_int.const_mul _).add (integrable_const _)
    have hf35_int : Integrable (fun x => (f x) ^ ((3 : ℝ) / 5)) μ :=
      hdom_int.mono' (hf_int.aestronglyMeasurable.aemeasurable.pow_const ((3 : ℝ) / 5)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf_nn x) _)]; exact hyoung x)
    have hle := integral_mono hf35_int hdom_int hyoung
    rw [integral_add (hf_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, smul_eq_mul, Measure.real] at hle
    have h1 : lam0 ^ (-(2 : ℝ) / 3) * I0 = V0 ^ ((2 : ℝ) / 5) * I0 ^ ((3 : ℝ) / 5) := by
      dsimp [lam0]
      rw [← Real.rpow_mul (div_nonneg hI_pos.le hV_pos.le),
        show ((3 : ℝ) / 5) * (-(2 : ℝ) / 3) = -(2 : ℝ) / 5 by ring,
        Real.div_rpow hI_pos.le hV_pos.le, div_eq_mul_inv,
        show -(2 : ℝ) / 5 = -((2 : ℝ) / 5) by ring, Real.rpow_neg hV_pos.le, inv_inv]
      calc I0 ^ (-((2 : ℝ) / 5)) * V0 ^ ((2 : ℝ) / 5) * I0
          = V0 ^ ((2 : ℝ) / 5) * (I0 ^ (-((2 : ℝ) / 5)) * I0 ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = V0 ^ ((2 : ℝ) / 5) * I0 ^ ((3 : ℝ) / 5) := by rw [← Real.rpow_add hI_pos]; congr 2; ring
    have h2 : V0 * lam0 = V0 ^ ((2 : ℝ) / 5) * I0 ^ ((3 : ℝ) / 5) := by
      dsimp [lam0]
      rw [Real.div_rpow hI_pos.le hV_pos.le, div_eq_mul_inv, ← Real.rpow_neg hV_pos.le]
      calc V0 * (I0 ^ ((3 : ℝ) / 5) * V0 ^ (-((3 : ℝ) / 5)))
          = (V0 ^ (1 : ℝ) * V0 ^ (-((3 : ℝ) / 5))) * I0 ^ ((3 : ℝ) / 5) := by rw [Real.rpow_one]; ring
        _ = V0 ^ ((2 : ℝ) / 5) * I0 ^ ((3 : ℝ) / 5) := by rw [← Real.rpow_add hV_pos]; congr 2; ring
    calc ∫ x, (f x) ^ ((3 : ℝ) / 5) ∂μ
        ≤ (3 / 5 : ℝ) * lam0 ^ (-(2 : ℝ) / 3) * I0 + V0 * ((2 / 5 : ℝ) * lam0) := hle
      _ = (3 / 5 : ℝ) * (lam0 ^ (-(2 : ℝ) / 3) * I0) + (2 / 5 : ℝ) * (V0 * lam0) := by ring
      _ = V0 ^ ((2 : ℝ) / 5) * I0 ^ ((3 : ℝ) / 5) := by rw [h1, h2]; ring

set_option maxHeartbeats 2000000 in
/-- Uniform `L¹`-in-time pressure bound on `B_R(0)` for any rescaled solution `(zH, z_meas, g_res, F_res, p_res)`
satisfying `supCenteredEnergy ≤ M²`. -/
lemma rescaled_pressure_ball_bound
    (c : CIJPProfileData) (ns : MollifiedNSFacts)
    {a : ℝ} (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (i : Fin m)
    {M R : ℝ} (hM : 0 < M) (hR : 1 ≤ R) :
    ∃ C_p : ℝ, 0 < C_p ∧
      ∀ (b : Fin m → Set.Icc (-1 : ℝ) 1) (ε h t : ℝ)
        (w0 : EnergySpace) (w : ℝ → EnergySpace)
        (gradW : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ)
        (zH : ℝ → EnergySpace) (z_meas : ℝ → Space3 → Space3),
        0 < ε → ε < t → t ≤ 1 → 0 < h → h ≤ Real.sqrt ε →
        IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b) w0 ε h w gradW p →
        supCenteredEnergy w gradW (cfg.centers i) a ε t ≤ M ^ 2 →
        AEStronglyMeasurable (fun sy : ℝ × Space3 => z_meas sy.1 sy.2)
          ((volume.restrict (Set.Ioo (ε / t) 1)).prod (volume : Measure Space3)) →
        (∀ s ∈ Set.Icc (ε / t) 1, z_meas s =ᵐ[volume] fun y => (Real.sqrt t) ^ (1 - 2 * a) • (w (t * s)).1 (cfg.centers i + Real.sqrt t • y)) →
        (∀ s ∈ Set.Icc (ε / t) 1, ((zH s).1 : Space3 → Space3) =ᵐ[volume] z_meas s) →
        (∀ k : Fin 3, MemLp (fun sy : ℝ × Space3 => (Real.sqrt t) ^ (2 - 2 * a) • gradW (t * sy.1) (cfg.centers i + Real.sqrt t • sy.2) k) 2
          ((volume.restrict (Set.Ioo (ε / t) 1)).prod (volume : Measure Space3))) →
        (∀ᵐ s ∂(volume.restrict (Set.Ioo (ε / t) 1)),
          ∀ k : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
            ∫ y : Space3, inner ℝ ((Real.sqrt t) ^ (2 - 2 * a) • gradW (t * s) (cfg.centers i + Real.sqrt t • y) k) (η y) =
              -(∫ y : Space3, inner ℝ (z_meas s y) (partialDerivVec k η y))) →
        (∀ᵐ s ∂(volume.restrict (Set.Ioo (ε / t) 1)),
          (fun y => (Real.sqrt t) ^ (2 - 2 * a) * p (t * s) (cfg.centers i + Real.sqrt t • y)) =ᵐ[volume]
            ns.rieszPressure (fun y r0 k0 =>
              t ^ a * outerProd (z_meas s y) (mollify ker (h / Real.sqrt t) (z_meas s) y) r0 k0
              + outerProd (z_meas s y) (Real.sqrt t • multiApproxProfile c θ cfg b (t * s) (cfg.centers i + Real.sqrt t • y)) r0 k0
              + outerProd (Real.sqrt t • multiApproxProfile c θ cfg b (t * s) (cfg.centers i + Real.sqrt t • y)) (z_meas s y) r0 k0
              + t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + Real.sqrt t • y) r0 k0)) →
        MemLp (fun sy : ℝ × Space3 => (Real.sqrt t) ^ (2 - 2 * a) * p (t * sy.1) (cfg.centers i + Real.sqrt t • sy.2)) 2
          ((volume.restrict (Set.Ioo (ε / t) 1)).prod (volume : Measure Space3)) →
        ∀ s1 ∈ Set.Icc (ε / t) 1, ∀ s2 ∈ Set.Icc (ε / t) 1, s1 ≤ s2 →
          ∫ s in Set.Ioo s1 s2, ∫ y in Metric.ball (0 : Space3) R,
            |(Real.sqrt t) ^ (2 - 2 * a) * p (t * s) (cfg.centers i + Real.sqrt t • y)| ≤
              C_p * ((s2 - s1) + Real.sqrt (s2 - s1) + (s2 - s1) ^ ((2 : ℝ) / 5)) := by
  have ha_pos : 0 < a := lt_trans (by linarith [c.lam_bounds.1]) ha1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos hR
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hd_lt1 : d < 1 := by dsimp [d]; linarith
  rcases multiApproxProfile_memLp2_and_bdd c θ cfg with ⟨CV, hCV, hCV_bd⟩
  rcases multiDefectTensor_uniform_L2_bound c θ cfg with ⟨CD, hCD, hCD_bd⟩
  let V_R : ℝ := (volume (Metric.ball (0 : Space3) R)).toReal
  have hVR_nn : 0 ≤ V_R := ENNReal.toReal_nonneg
  let V_1 : ℝ := (volume (Metric.ball (0 : Space3) 1)).toReal
  have hV1_nn : 0 ≤ V_1 := ENNReal.toReal_nonneg
  -- Explicit uniform constants for all 5 Riesz pressure pieces!
  let E_GN : ℝ := (M * (2 * R + 1) ^ d) ^ 2
  let C_GN_tot : ℝ := ns.C_GN * E_GN ^ ((2 : ℝ) / 3) * (E_GN + (2 * R + 1) ^ (-(2 : ℝ)) * E_GN)
  let C_53 : ℝ := ns.C_CZ53 * (9 ^ ((5 : ℝ) / 6) * (2 * C_GN_tot))
  let K1 : ℝ := V_R ^ ((2 : ℝ) / 5) * C_53 ^ ((3 : ℝ) / 5)
  let ρ_nl : ℝ := (2 : ℝ) ^ (4 * a - 2)
  have hρnl_lt1 : ρ_nl < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let A_nl : ℝ := 3 * (2 * R) ^ (-(3 : ℝ)) * (M * (4 * R) ^ d) * (M * (5 * R) ^ d)
  let K2 : ℝ := V_R * (ns.C_CZ_far * (A_nl / (1 - ρ_nl)))
  let K3 : ℝ := 2 * (Real.sqrt V_R * Real.sqrt (ns.C_CZ2 * (4 * CV ^ 2 * (M * (2 * R) ^ d) ^ 2)))
  let ρ_dr : ℝ := (2 : ℝ) ^ (2 * a - 1)
  have hρdr_lt1 : ρ_dr < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let A_dr : ℝ := 6 * CV * (2 * R) ^ (-(3 : ℝ)) * Real.sqrt (V_1 * (4 * R) ^ 3) * (M * (4 * R) ^ d)
  let K4 : ℝ := 2 * (V_R * (ns.C_CZ_far * (A_dr / (1 - ρ_dr))))
  let K5 : ℝ := Real.sqrt V_R * Real.sqrt (ns.C_CZ2 * CD)
  let C_p : ℝ := K1 + K2 + K3 + K4 + K5 + 1
  have hC_p_pos : 0 < C_p := by
    have h1 : 0 ≤ K1 := by dsimp [K1, C_53, C_GN_tot, E_GN]; positivity [ns.C_CZ53_pos, ns.C_GN_pos]
    have h2 : 0 ≤ K2 := by dsimp [K2, A_nl]; exact mul_nonneg hVR_nn (mul_nonneg ns.C_CZ_far_pos.le (div_nonneg (by positivity) (by linarith)))
    have h3 : 0 ≤ K3 := by dsimp [K3]; positivity
    have h4 : 0 ≤ K4 := by dsimp [K4, A_dr]; exact mul_nonneg zero_le_two (mul_nonneg hVR_nn (mul_nonneg ns.C_CZ_far_pos.le (div_nonneg (by positivity) (by linarith))))
    have h5 : 0 ≤ K5 := by dsimp [K5]; positivity
    dsimp [C_p]; linarith
  refine ⟨C_p, hC_p_pos, fun b ε h t w0 w gradW p zH z_meas hε hεt ht1 hh hh_le hreg hE
    hz_asm hz_ae hzH_ae hg_mem hwg hp_riesz hp_mem s1 hs1 s2 hs2 h12 => ?_⟩
  have ht_pos : 0 < t := lt_trans hε hεt
  have hr_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hσ_pos : 0 < ε / t := div_pos hε ht_pos
  have hσ_lt1 : ε / t < 1 := (div_lt_one ht_pos).mpr hεt
  have hδ_pos : 0 < h / Real.sqrt t := div_pos hh hr_pos
  have hδ_le1 : h / Real.sqrt t ≤ 1 := by
    rw [div_le_one hr_pos]; exact hh_le.trans (Real.sqrt_le_sqrt hεt.le)
  let r := Real.sqrt t
  let σ := ε / t
  let V_res : ℝ → Space3 → Space3 := fun s y => r • multiApproxProfile c θ cfg b (t * s) (cfg.centers i + r • y)
  let D_res : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y r0 k0 =>
    t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0
  let g_res : ℝ → Space3 → Fin 3 → Space3 := fun s y k =>
    r ^ (2 - 2 * a) • gradW (t * s) (cfg.centers i + r • y) k
  let p_res : ℝ → Space3 → ℝ := fun s y => r ^ (2 - 2 * a) * p (t * s) (cfg.centers i + r • y)
  let B2 : Set Space3 := Metric.ball (0 : Space3) (2 * R)
  -- Rescaled ball energy bounds for `z_meas` and `g_res`
  have hres_ball := rescaled_ball_energy_le_of_supCenteredEnergy ha_pos hε hεt.le ht1 hM hreg.continuous_H
    hreg.grad_memLp2 (cfg.centers i) hE
  have hz_ball : ∀ s ∈ Set.Icc σ 1, ∀ ρ0 : ℝ, 1 ≤ ρ0 →
      ∫ y in Metric.ball (0 : Space3) ρ0, ‖z_meas s y‖ ^ 2 ≤ (M * ρ0 ^ d) ^ 2 := by
    intro s hs ρ0 hρ0
    have hts : t * s ∈ Set.Icc ε t := ⟨by have h1 := mul_le_mul_of_nonneg_left hs.1 ht_pos.le; rwa [mul_div_cancel₀ _ ht_pos.ne'] at h1,
      by nlinarith [hs.2]⟩
    have hcongr : ∫ y in Metric.ball (0 : Space3) ρ0, ‖z_meas s y‖ ^ 2 =
        ∫ y in Metric.ball (0 : Space3) ρ0, ‖t ^ ((1 : ℝ) / 2 - a) • (w (t * s)).1 (cfg.centers i + r • y)‖ ^ 2 := by
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hz_ae s hs] with y hy
      rw [hy]; congr 2; dsimp [r]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht_pos.le]; congr 1; ring
    rw [hcongr]; exact hres_ball.1 (t * s) hts ρ0 hρ0
  have hg_ball : ∀ ρ0 : ℝ, 1 ≤ ρ0 →
      ∫ s in Set.Ioo σ 1, ∫ y in Metric.ball (0 : Space3) ρ0, gradNormSq g_res s y ≤ (M * ρ0 ^ d) ^ 2 := by
    intro ρ0 hρ0
    have hρ0_pos : 0 < ρ0 := lt_of_lt_of_le one_pos hρ0
    have hinner : ∀ s : ℝ, ∫ y in Metric.ball (0 : Space3) ρ0, gradNormSq g_res s y =
        ((r ^ (2 - 2 * a)) ^ 2 * r ^ (-(3 : ℝ))) * ∫ x in Metric.ball (cfg.centers i) (ρ0 * r), gradNormSq gradW (t * s) x := by
      intro s
      have hrew : (fun y : Space3 => gradNormSq g_res s y) =
          fun y => (r ^ (2 - 2 * a)) ^ 2 * gradNormSq gradW (t * s) (cfg.centers i + r • y) := by
        funext y; unfold gradNormSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [g_res]; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _), mul_pow]
      rw [hrew, integral_const_mul, setIntegral_ball_comp_add_smul (cfg.centers i) hr_pos hρ0_pos,
        smul_eq_mul, mul_comm r ρ0, mul_assoc]
    simp_rw [hinner]
    rw [integral_const_mul]
    have hcomp : ∫ s in Set.Ioo σ 1, ∫ x in Metric.ball (cfg.centers i) (ρ0 * r), gradNormSq gradW (t * s) x =
        t⁻¹ * ∫ q in Set.Ioo ε t, ∫ x in Metric.ball (cfg.centers i) (ρ0 * r), gradNormSq gradW q x := by
      let G : ℝ → ℝ := fun q => ∫ x in Metric.ball (cfg.centers i) (ρ0 * r), gradNormSq gradW q x
      have h0 : t * ∫ s in σ..1, G (t * s) = ∫ q in (t * σ)..(t * 1), G q :=
        intervalIntegral.mul_integral_comp_mul_left t
      have hleft : t * σ = ε := mul_div_cancel₀ _ ht_pos.ne'
      rw [hleft, mul_one, intervalIntegral.integral_of_le hεt.le, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le hσ_lt1.le, integral_Ioc_eq_integral_Ioo] at h0
      calc ∫ s in Set.Ioo σ 1, G (t * s)
          = t⁻¹ * (t * ∫ s in Set.Ioo σ 1, G (t * s)) := by rw [inv_mul_cancel_left₀ ht_pos.ne']
        _ = t⁻¹ * ∫ q in Set.Ioo ε t, G q := by rw [h0]
    rw [hcomp, ← mul_assoc]
    have hcoeff : (r ^ (2 - 2 * a)) ^ 2 * r ^ (-(3 : ℝ)) * t⁻¹ = t ^ (-(1 : ℝ) / 2 - 2 * a) := by
      dsimp [r]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr_pos.le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul ht_pos.le, ← Real.rpow_mul ht_pos.le, ← Real.rpow_neg_one,
        ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
      congr 1; ring
    have hrpow_split : (ρ0 * r) ^ (2 * d) = ρ0 ^ (2 * d) * t ^ d := by
      rw [Real.mul_rpow hρ0_pos.le hr_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul ht_pos.le]
      congr 2; ring
    rw [hcoeff]
    calc t ^ (-(1 : ℝ) / 2 - 2 * a) * ∫ q in Set.Ioo ε t, ∫ x in Metric.ball (cfg.centers i) (ρ0 * r), gradNormSq gradW q x
        ≤ t ^ (-(1 : ℝ) / 2 - 2 * a) * (M ^ 2 * (ρ0 * r) ^ (2 * d)) :=
          mul_le_mul_of_nonneg_left (hres_ball.2 ρ0 hρ0) (Real.rpow_nonneg ht_pos.le _)
      _ = M ^ 2 * ρ0 ^ (2 * d) * (t ^ (-(1 : ℝ) / 2 - 2 * a) * t ^ d) := by rw [hrpow_split]; ring
      _ = (M * ρ0 ^ d) ^ 2 := by
          rw [← Real.rpow_add ht_pos, show (-(1 : ℝ) / 2 - 2 * a) + d = 0 by dsimp [d]; ring,
            Real.rpow_zero, mul_one, mul_pow, ← Real.rpow_natCast (ρ0 ^ d) 2, ← Real.rpow_mul hρ0_pos.le]
          congr 2; ring
  -- Apply Gagliardo--Nirenberg on `B_{2R + 1}`!
  have hGN := ns.gagliardo_nirenberg_3d_ball σ 1 (2 * R + 1) E_GN E_GN z_meas g_res
    hσ_lt1 (by linarith) (sq_nonneg _) (sq_nonneg _)
    (hz_asm.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))
    (fun k => (hg_mem k).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))
    (by filter_upwards [hwg] with s hs k η hη _; exact hs k η hη)
    (fun s hs => ⟨((Lp.memLp (zH s).1).ae_eq (hzH_ae s ⟨hs.1.le, hs.2.le⟩)).restrict (s := Metric.ball 0 (2 * R + 1)),
      hz_ball s ⟨hs.1.le, hs.2.le⟩ (2 * R + 1) (by linarith)⟩)
    (hg_ball (2 * R + 1) (by linarith))
  have hGN_bd : ∫ s in Set.Ioo σ 1, ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_meas s y‖ ^ ((10 : ℝ) / 3) ≤ C_GN_tot := by
    have h1 := hGN.2
    have hlen : 1 - σ ≤ 1 := by linarith
    have hstep : E_GN + (2 * R + 1) ^ (-(2 : ℝ)) * (1 - σ) * E_GN ≤ E_GN + (2 * R + 1) ^ (-(2 : ℝ)) * E_GN := by
      have hnn : 0 ≤ (2 * R + 1) ^ (-(2 : ℝ)) * E_GN := by dsimp [E_GN]; positivity
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left hstep (by dsimp [E_GN]; positivity [ns.C_GN_pos]))
  -- Define the 5 tensor pieces for fixed `s ∈ (σ, 1)`
  classical
  let F1 : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y r0 k0 =>
    if y ∈ B2 then t ^ a * outerProd (z_meas s y) (mollify ker (h / r) (z_meas s) y) r0 k0 else 0
  let F2 : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y r0 k0 =>
    if y ∉ B2 then t ^ a * outerProd (z_meas s y) (mollify ker (h / r) (z_meas s) y) r0 k0 else 0
  let F3 : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y r0 k0 =>
    if y ∈ B2 then outerProd (z_meas s y) (V_res s y) r0 k0 + outerProd (V_res s y) (z_meas s y) r0 k0 else 0
  let F4 : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y r0 k0 =>
    if y ∉ B2 then outerProd (z_meas s y) (V_res s y) r0 k0 + outerProd (V_res s y) (z_meas s y) r0 k0 else 0
  let F5 : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := D_res
  have h153 : (1 : ℝ≥0∞) ≤ (5 : ℝ≥0∞) / 3 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
  -- For EVERY `s ∈ Set.Ioo σ 1`, verify `MemLp` of `F1..F5` and split `ns.rieszPressure`!
  have hF_split_mem : ∀ s ∈ Set.Ioo σ 1,
      (∀ r0 k0, MemLp (fun y => F1 s y r0 k0) ((5 : ℝ≥0∞) / 3) volume) ∧
      (∀ r0 k0, MemLp (fun y => F2 s y r0 k0) ((5 : ℝ≥0∞) / 3) volume) ∧
      (∀ r0 k0, MemLp (fun y => F3 s y r0 k0) 2 volume) ∧
      (∀ r0 k0, MemLp (fun y => F4 s y r0 k0) ((5 : ℝ≥0∞) / 3) volume) ∧
      (∀ r0 k0, MemLp (fun y => F5 s y r0 k0) 2 volume) ∧
      (∀ r0 k0, MemLp (fun y => F3 s y r0 k0 + F4 s y r0 k0) ((5 : ℝ≥0∞) / 3) volume) := by
    intro s hs
    have hs_cc : s ∈ Set.Icc σ 1 := ⟨hs.1.le, hs.2.le⟩
    have hts_pos : 0 < t * s := mul_pos ht_pos (lt_trans hσ_pos hs.1)
    have hts_le1 : t * s ≤ 1 := by nlinarith [hs.2, ht1]
    have hz_s : MemLp (z_meas s) 2 volume := (Lp.memLp (zH s).1).ae_eq (hzH_ae s hs_cc)
    have hm_s : MemLp (mollify ker (h / r) (z_meas s)) 2 volume := (integral_mollify_sq_le ker hδ_pos hz_s).1
    rcases norm_mollify_le_const_mul_norm ker hδ_pos with ⟨CK, hCK, hCK_bd⟩
    have hm_bdd : ∀ y : Space3, ‖mollify ker (h / r) (z_meas s) y‖ ≤ CK * ‖(zH s).1‖ := fun y => by
      rw [mollify_congr_ae ker (h / r) (hzH_ae s hs_cc).symm y]; exact hCK_bd (zH s).1 y
    have hV_s_mem : MemLp (V_res s) 2 volume := by
      have h1 := (hCV_bd b (t * s) hts_pos hts_le1).1
      have h2 := (memLp_comp_add_smul (h1.toLp _) (cfg.centers i) hr_pos).const_smul r
      refine h2.ae_eq ?_
      have hqmp : QuasiMeasurePreserving (fun y : Space3 => cfg.centers i + r • y) volume volume := by
        let e : Space3 ≃ₜ Space3 := (Homeomorph.smulOfNeZero r hr_pos.ne').trans (Homeomorph.addLeft (cfg.centers i))
        have hfun : (fun y : Space3 => cfg.centers i + r • y) = ⇑e := by funext y; rfl
        rw [hfun]; refine ⟨e.measurable, Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_⟩
        rw [Measure.map_apply e.measurable hS]
        have hpre : e ⁻¹' S = r⁻¹ • ((fun u => cfg.centers i + u) ⁻¹' S) := by
          ext y; constructor
          · intro hy; exact ⟨r • y, hy, inv_smul_smul₀ hr_pos.ne' y⟩
          · rintro ⟨u, hu, heq⟩
            have hu' : u = r • y := by rw [← heq, smul_inv_smul₀ hr_pos.ne']
            simpa [e, hu'] using hu
        change volume (e ⁻¹' S) = 0; rw [hpre, Measure.addHaar_smul, finrank_euclideanSpace_fin]
        have hsh := (measurePreserving_add_left (volume : Measure Space3) (cfg.centers i)).measure_preimage hS.nullMeasurableSet
        rw [hsh, h0, mul_zero]
      filter_upwards [hqmp.ae_eq_comp h1.coeFn_toLp] with y hy
      dsimp only [Function.comp_apply] at hy
      change r • (h1.toLp _ : Space3 → Space3) (cfg.centers i + r • y) = _
      rw [hy]
    have hV_s_bdd : ∀ y : Space3, ‖V_res s y‖ ≤ CV / Real.sqrt s := fun y => by
      dsimp [V_res]; rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
      have h1 := (hCV_bd b (t * s) hts_pos hts_le1).2 (cfg.centers i + r • y)
      rw [Real.sqrt_mul ht_pos.le s] at h1
      calc r * ‖multiApproxProfile c θ cfg b (t * s) (cfg.centers i + r • y)‖
          ≤ r * (CV / (r * Real.sqrt s)) := mul_le_mul_of_nonneg_left h1 hr_pos.le
        _ = (r * r⁻¹) * (CV * (Real.sqrt s)⁻¹) := by rw [div_eq_mul_inv, mul_inv]; ring
        _ = CV / Real.sqrt s := by rw [mul_inv_cancel₀ hr_pos.ne', one_mul, div_eq_mul_inv]
    have hnl_53 : ∀ r0 k0 : Fin 3, MemLp (fun y : Space3 =>
        t ^ a * outerProd (z_meas s y) (mollify ker (h / r) (z_meas s) y) r0 k0) ((5 : ℝ≥0∞) / 3) volume := fun r0 k0 => by
      have h1 := memLp_five_thirds_mul_of_memLp_two_bdd (mul_nonneg hCK.le (norm_nonneg _))
        (memLp_coord hz_s r0) (memLp_coord hm_s k0) fun y => by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le _ k0).trans (hm_bdd y)
      exact h1.const_mul (t ^ a)
    have hdr_53 : ∀ r0 k0 : Fin 3, MemLp (fun y : Space3 =>
        outerProd (z_meas s y) (V_res s y) r0 k0 + outerProd (V_res s y) (z_meas s y) r0 k0) ((5 : ℝ≥0∞) / 3) volume := fun r0 k0 => by
      have h1 := memLp_five_thirds_mul_of_memLp_two_bdd (div_nonneg hCV.le (Real.sqrt_nonneg s))
        (memLp_coord hz_s r0) (memLp_coord hV_s_mem k0) fun y => by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le _ k0).trans (hV_s_bdd y)
      have h2 := memLp_five_thirds_mul_of_memLp_two_bdd (div_nonneg hCV.le (Real.sqrt_nonneg s))
        (memLp_coord hz_s k0) (memLp_coord hV_s_mem r0) fun y => by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le _ r0).trans (hV_s_bdd y)
      exact h1.add (h2.ae_eq (Filter.Eventually.of_forall fun y => by
        show (z_meas s y).ofLp k0 * (V_res s y).ofLp r0 = outerProd (V_res s y) (z_meas s y) r0 k0
        unfold outerProd; ring))
    have hdr_2 : ∀ r0 k0 : Fin 3, MemLp (fun y : Space3 =>
        outerProd (z_meas s y) (V_res s y) r0 k0 + outerProd (V_res s y) (z_meas s y) r0 k0) 2 volume := fun r0 k0 => by
      have h1 : MemLp (fun y : Space3 => outerProd (z_meas s y) (V_res s y) r0 k0) 2 volume :=
        (hz_s.norm.const_mul (CV / Real.sqrt s)).mono'
          ((memLp_coord hz_s r0).aestronglyMeasurable.mul (memLp_coord hV_s_mem k0).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, outerProd, abs_mul]
            have ha0 : |z_meas s y r0| ≤ ‖z_meas s y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z_meas s y) r0
            have hb0 : |V_res s y k0| ≤ CV / Real.sqrt s :=
              le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (V_res s y) k0) (hV_s_bdd y)
            calc |z_meas s y r0| * |V_res s y k0| ≤ ‖z_meas s y‖ * (CV / Real.sqrt s) := mul_le_mul ha0 hb0 (abs_nonneg _) (norm_nonneg _)
              _ = CV / Real.sqrt s * ‖z_meas s y‖ := mul_comm _ _)
      have h2 : MemLp (fun y : Space3 => outerProd (V_res s y) (z_meas s y) r0 k0) 2 volume :=
        (hz_s.norm.const_mul (CV / Real.sqrt s)).mono'
          ((memLp_coord hV_s_mem r0).aestronglyMeasurable.mul (memLp_coord hz_s k0).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, outerProd, abs_mul]
            have ha0 : |V_res s y r0| ≤ CV / Real.sqrt s :=
              le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (V_res s y) r0) (hV_s_bdd y)
            have hb0 : |z_meas s y k0| ≤ ‖z_meas s y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z_meas s y) k0
            exact mul_le_mul ha0 hb0 (abs_nonneg _) (by positivity))
      exact h1.add h2
    have hdef_2 : ∀ r0 k0 : Fin 3, MemLp (fun y : Space3 => F5 s y r0 k0) 2 volume := fun r0 k0 => by
      have hD0 := (hCD_bd b (t * s) hts_pos hts_le1).1 r0 k0
      have hmeas : AEStronglyMeasurable (fun y : Space3 => F5 s y r0 k0) volume :=
        ((continuous_multiDefectTensor_slice c θ cfg b hts_pos hts_le1 (cfg.centers i) r r0 k0).const_mul (t ^ (1 - a))).aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
      have hsq := ((hD0.norm.integrable_sq.comp_add_left (cfg.centers i)).comp_smul hr_pos.ne').const_mul ((t ^ (1 - a)) ^ 2)
      refine hsq.congr (Filter.Eventually.of_forall fun y => ?_)
      change (t ^ (1 - a)) ^ 2 * ‖multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0‖ ^ 2 =
        ‖t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0‖ ^ 2
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _), mul_pow]
    have hB2_meas : MeasurableSet B2 := measurableSet_ball
    refine ⟨fun r0 k0 => ?_, fun r0 k0 => ?_, fun r0 k0 => ?_, fun r0 k0 => ?_, hdef_2, fun r0 k0 => ?_⟩
    · refine (hnl_53 r0 k0).norm.mono'
        (((hnl_53 r0 k0).aestronglyMeasurable.indicator hB2_meas).congr
          (Filter.Eventually.of_forall fun y => by by_cases hy : y ∈ B2 <;> simp [F1, Set.indicator, hy]))
        (Filter.Eventually.of_forall fun y => by by_cases hy : y ∈ B2 <;> simp [F1, hy]; positivity)
    · refine (hnl_53 r0 k0).norm.mono'
        (((hnl_53 r0 k0).aestronglyMeasurable.indicator hB2_meas.compl).congr
          (Filter.Eventually.of_forall fun y => by by_cases hy : y ∈ B2 <;> simp [F2, Set.indicator, hy]))
        (Filter.Eventually.of_forall fun y => by by_cases hy : y ∈ B2 <;> simp [F2, hy]; positivity)
    · refine (hdr_2 r0 k0).norm.mono'
        (((hdr_2 r0 k0).aestronglyMeasurable.indicator hB2_meas).congr
          (Filter.Eventually.of_forall fun y => by by_cases hy : y ∈ B2 <;> simp [F3, Set.indicator, hy]))
        (Filter.Eventually.of_forall fun y => by by_cases hy : y ∈ B2 <;> simp [F3, hy])
    · refine (hdr_53 r0 k0).norm.mono'
        (((hdr_53 r0 k0).aestronglyMeasurable.indicator hB2_meas.compl).congr
          (Filter.Eventually.of_forall fun y => by by_cases hy : y ∈ B2 <;> simp [F4, Set.indicator, hy]))
        (Filter.Eventually.of_forall fun y => by by_cases hy : y ∈ B2 <;> simp [F4, hy])
    · exact (hdr_53 r0 k0).ae_eq (Filter.Eventually.of_forall fun y => by by_cases hy : y ∈ B2 <;> simp [F3, F4, hy])
  -- Pointwise a.e. triangle inequality: for a.e. `s ∈ (σ, 1)`, `|p_res s y| ≤ ∑_{q=1}^5 |ℛ(F_q s) y|`!
  have hp_tri_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ 1)), ∀ᵐ y : Space3,
      |p_res s y| ≤ |ns.rieszPressure (F1 s) y| + |ns.rieszPressure (F2 s) y| +
        |ns.rieszPressure (F3 s) y| + |ns.rieszPressure (F4 s) y| + |ns.rieszPressure (F5 s) y| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hp_riesz] with s hs hp_s
    rcases hF_split_mem s hs with ⟨h1m, h2m, h3m, h4m, h5m, h34_53⟩
    have ha12 := ns.rieszPressure_add (F1 s) (F2 s) (fun r0 k0 => Or.inr (h1m r0 k0)) (fun r0 k0 => Or.inr (h2m r0 k0))
    have ha34 := ns.rieszPressure_add (F3 s) (F4 s) (fun r0 k0 => Or.inl (h3m r0 k0)) (fun r0 k0 => Or.inr (h4m r0 k0))
    have h12_53 : ∀ r0 k0, MemLp (fun y => F1 s y r0 k0 + F2 s y r0 k0) ((5 : ℝ≥0∞) / 3) volume := fun r0 k0 =>
      (h1m r0 k0).add (h2m r0 k0)
    have ha1234 := ns.rieszPressure_add (fun y r0 k0 => F1 s y r0 k0 + F2 s y r0 k0)
      (fun y r0 k0 => F3 s y r0 k0 + F4 s y r0 k0) (fun r0 k0 => Or.inr (h12_53 r0 k0)) (fun r0 k0 => Or.inr (h34_53 r0 k0))
    have h1234_53 : ∀ r0 k0, MemLp (fun y => (F1 s y r0 k0 + F2 s y r0 k0) + (F3 s y r0 k0 + F4 s y r0 k0)) ((5 : ℝ≥0∞) / 3) volume :=
      fun r0 k0 => (h12_53 r0 k0).add (h34_53 r0 k0)
    have ha_all := ns.rieszPressure_add (fun y r0 k0 => (F1 s y r0 k0 + F2 s y r0 k0) + (F3 s y r0 k0 + F4 s y r0 k0))
      (F5 s) (fun r0 k0 => Or.inr (h1234_53 r0 k0)) (fun r0 k0 => Or.inl (h5m r0 k0))
    have hF_eq_sum : (fun y r0 k0 =>
        t ^ a * outerProd (z_meas s y) (mollify ker (h / r) (z_meas s) y) r0 k0
        + outerProd (z_meas s y) (V_res s y) r0 k0
        + outerProd (V_res s y) (z_meas s y) r0 k0
        + D_res s y r0 k0) =
        fun y r0 k0 => ((F1 s y r0 k0 + F2 s y r0 k0) + (F3 s y r0 k0 + F4 s y r0 k0)) + F5 s y r0 k0 := by
      funext y r0 k0
      by_cases hy : y ∈ B2 <;> simp [F1, F2, F3, F4, F5, hy] <;> ring
    filter_upwards [hp_s, ha_all, ha1234, ha12, ha34] with y hy0 hy1 hy2 hy3 hy4
    change p_res s y = _ at hy0
    rw [hy0, hF_eq_sum, hy1, hy2, hy3, hy4]
    linarith [abs_add_le (ns.rieszPressure (F1 s) y + ns.rieszPressure (F2 s) y + (ns.rieszPressure (F3 s) y + ns.rieszPressure (F4 s) y))
        (ns.rieszPressure (F5 s) y),
      abs_add_le (ns.rieszPressure (F1 s) y + ns.rieszPressure (F2 s) y) (ns.rieszPressure (F3 s) y + ns.rieszPressure (F4 s) y),
      abs_add_le (ns.rieszPressure (F1 s) y) (ns.rieszPressure (F2 s) y),
      abs_add_le (ns.rieszPressure (F3 s) y) (ns.rieszPressure (F4 s) y)]
  -- Bound each of the 5 pieces on `B_R` for fixed `s ∈ (σ, 1)`!
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space3) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hVR_eq : (volume.restrict (Metric.ball (0 : Space3) R) Set.univ).toReal = V_R := by
    rw [Measure.restrict_apply_univ]
  have hGN_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ 1)),
      IntegrableOn (fun y : Space3 => ‖z_meas s y‖ ^ ((10 : ℝ) / 3)) (Metric.ball (0 : Space3) (2 * R + 1)) := by
    have hp0 : ((10 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
    have hptop : ((10 : ℝ≥0∞) / 3) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    have htoReal : ((10 : ℝ≥0∞) / 3).toReal = (10 : ℝ) / 3 := by rw [ENNReal.toReal_div]; norm_num
    have hint_prod : Integrable (fun sy : ℝ × Space3 => ‖z_meas sy.1 sy.2‖ ^ ((10 : ℝ) / 3))
        ((volume.restrict (Set.Ioo σ 1)).prod (volume.restrict (Metric.ball (0 : Space3) (2 * R + 1)))) := by
      have h1 := hGN.1.integrable_norm_rpow hp0 hptop
      simpa [htoReal] using h1
    exact hint_prod.prod_right_ae
  -- Piece 1 bound: for a.e. `s ∈ (σ, 1)`, `∫_{B_R} |ℛ(F1 s)| ≤ V_R^{2/5} * (C_CZ53 * 9^{5/6} * 2)^{3/5} * (g1 s)^{3/5}`!
  let g1 : ℝ → ℝ := fun s => ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_meas s y‖ ^ ((10 : ℝ) / 3)
  have hg1_int : IntegrableOn g1 (Set.Ioo σ 1) := by
    have hp0 : ((10 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
    have hptop : ((10 : ℝ≥0∞) / 3) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    have htoReal : ((10 : ℝ≥0∞) / 3).toReal = (10 : ℝ) / 3 := by rw [ENNReal.toReal_div]; norm_num
    have hint_prod : Integrable (fun sy : ℝ × Space3 => ‖z_meas sy.1 sy.2‖ ^ ((10 : ℝ) / 3))
        ((volume.restrict (Set.Ioo σ 1)).prod (volume.restrict (Metric.ball (0 : Space3) (2 * R + 1)))) := by
      simpa [htoReal] using hGN.1.integrable_norm_rpow hp0 hptop
    exact hint_prod.integral_prod_left
  have hB1 : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ 1)),
      ∫ y in Metric.ball (0 : Space3) R, |ns.rieszPressure (F1 s) y| ≤
        V_R ^ ((2 : ℝ) / 5) * (ns.C_CZ53 * (9 ^ ((5 : ℝ) / 6) * 2)) ^ ((3 : ℝ) / 5) * (g1 s) ^ ((3 : ℝ) / 5) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hGN_ae] with s hs hz103_s
    rcases hF_split_mem s hs with ⟨h1m, _, _, _, _⟩
    rcases ns.rieszPressure_L53 (F1 s) h1m with ⟨hp1_mem, hp1_bd⟩
    have hp0 : ((5 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
    have hptop : ((5 : ℝ≥0∞) / 3) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    have htoReal : ((5 : ℝ≥0∞) / 3).toReal = (5 : ℝ) / 3 := by rw [ENNReal.toReal_div]; norm_num
    have hp1_53 : IntegrableOn (fun y : Space3 => |ns.rieszPressure (F1 s) y| ^ ((5 : ℝ) / 3))
        (Metric.ball (0 : Space3) R) := by
      have h1 : Integrable (fun y : Space3 => |ns.rieszPressure (F1 s) y| ^ ((5 : ℝ) / 3)) volume := by
        simpa [htoReal, Real.norm_eq_abs] using hp1_mem.integrable_norm_rpow hp0 hptop
      exact h1.integrableOn
    have hhol := integral_rpow_three_fifths_le (μ := volume.restrict (Metric.ball (0 : Space3) R))
      (f := fun y => |ns.rieszPressure (F1 s) y| ^ ((5 : ℝ) / 3))
      (fun _ => Real.rpow_nonneg (abs_nonneg _) _) hp1_53
    rw [hVR_eq] at hhol
    have hlhs_eq : ∫ y in Metric.ball (0 : Space3) R, (|ns.rieszPressure (F1 s) y| ^ ((5 : ℝ) / 3)) ^ ((3 : ℝ) / 5) =
        ∫ y in Metric.ball (0 : Space3) R, |ns.rieszPressure (F1 s) y| := by
      refine setIntegral_congr_fun measurableSet_ball fun y _ => ?_
      rw [← Real.rpow_mul (abs_nonneg _), show ((5 : ℝ) / 3) * ((3 : ℝ) / 5) = 1 by ring, Real.rpow_one]
    rw [hlhs_eq] at hhol
    have hp1_ball_le : ∫ y in Metric.ball (0 : Space3) R, |ns.rieszPressure (F1 s) y| ^ ((5 : ℝ) / 3) ≤
        ns.C_CZ53 * (9 ^ ((5 : ℝ) / 6) * (2 * g1 s)) := by
      have h1_int : Integrable (fun y : Space3 => |ns.rieszPressure (F1 s) y| ^ ((5 : ℝ) / 3)) volume := by
        simpa [htoReal, Real.norm_eq_abs] using hp1_mem.integrable_norm_rpow hp0 hptop
      have hle_glob := (setIntegral_le_integral (s := Metric.ball (0 : Space3) R) h1_int
        (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)).trans hp1_bd
      refine hle_glob.trans (mul_le_mul_of_nonneg_left ?_ ns.C_CZ53_pos.le)
      have hz_s : MemLp (z_meas s) 2 volume := (Lp.memLp (zH s).1).ae_eq (hzH_ae s ⟨hs.1.le, hs.2.le⟩)
      have hzero_out : ∀ y ∉ B2, (tensorNormSq (F1 s y)) ^ ((5 : ℝ) / 6) = 0 := fun y hy => by
        have h0 : tensorNormSq (F1 s y) = 0 := by
          unfold tensorNormSq; exact Finset.sum_eq_zero fun r0 _ => Finset.sum_eq_zero fun k0 _ => by simp [F1, hy]
        rw [h0, Real.zero_rpow (by norm_num)]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
      have hz_B2 : IntegrableOn (fun y : Space3 => ‖z_meas s y‖ ^ ((10 : ℝ) / 3)) B2 :=
        hz103_s.mono_set (Metric.ball_subset_ball (by linarith))
      have hm_B2_le : ∫ y in B2, ‖mollify ker (h / r) (z_meas s) y‖ ^ ((10 : ℝ) / 3) ≤ g1 s := by
        have h1 := integral_ball_mollify_rpow_le ker hδ_pos (by positivity : 0 < 2 * R) hz_s
          (hz103_s.mono_set (Metric.ball_subset_ball (by linarith)))
        exact h1.trans (setIntegral_mono_set hz103_s (Filter.Eventually.of_forall fun _ =>
          Real.rpow_nonneg (norm_nonneg _) _) (Filter.Eventually.of_forall (Metric.ball_subset_ball (by linarith))))
      have hm_B2_int : IntegrableOn (fun y : Space3 => ‖mollify ker (h / r) (z_meas s) y‖ ^ ((10 : ℝ) / 3)) B2 := by
        have hm_c : Continuous (fun y : Space3 => mollify ker (h / r) (z_meas s) y) := by
          have heq : (fun y : Space3 => mollify ker (h / r) (z_meas s) y) = fun y => mollify ker (h / r) (zH s).1 y := by
            funext y; exact mollify_congr_ae ker (h / r) (hzH_ae s ⟨hs.1.le, hs.2.le⟩).symm y
          rw [heq]; exact continuous_mollify ker hδ_pos (zH s).1
        exact ((hm_c.norm.rpow_const (fun _ => Or.inr (by norm_num))).continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : Space3) (2 * R))).mono_set Metric.ball_subset_closedBall
      have hpt_F1 : ∀ y ∈ B2, (tensorNormSq (F1 s y)) ^ ((5 : ℝ) / 6) ≤
          9 ^ ((5 : ℝ) / 6) * (‖z_meas s y‖ ^ ((10 : ℝ) / 3) + ‖mollify ker (h / r) (z_meas s) y‖ ^ ((10 : ℝ) / 3)) := by
        intro y hy
        have hta_le1 : t ^ a ≤ 1 := Real.rpow_le_one ht_pos.le ht1 ha_pos.le
        have htsq : tensorNormSq (F1 s y) ≤ 9 * (‖z_meas s y‖ ^ 2 * ‖mollify ker (h / r) (z_meas s) y‖ ^ 2) := by
          unfold tensorNormSq
          have hterm : ∀ r0 k0 : Fin 3, (F1 s y r0 k0) ^ 2 ≤ ‖z_meas s y‖ ^ 2 * ‖mollify ker (h / r) (z_meas s) y‖ ^ 2 := by
            intro r0 k0
            simp only [F1, hy, ↓reduceIte, outerProd, mul_pow]
            have h1 : (z_meas s y r0) ^ 2 ≤ ‖z_meas s y‖ ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z_meas s y) r0) 2
            have h2 : (mollify ker (h / r) (z_meas s) y k0) ^ 2 ≤ ‖mollify ker (h / r) (z_meas s) y‖ ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (mollify ker (h / r) (z_meas s) y) k0) 2
            have h3 : (t ^ a) ^ 2 ≤ 1 := by nlinarith [Real.rpow_nonneg ht_pos.le a]
            have h12 : (z_meas s y r0) ^ 2 * (mollify ker (h / r) (z_meas s) y k0) ^ 2 ≤
                ‖z_meas s y‖ ^ 2 * ‖mollify ker (h / r) (z_meas s) y‖ ^ 2 :=
              mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
            calc (t ^ a) ^ 2 * ((z_meas s y r0) ^ 2 * (mollify ker (h / r) (z_meas s) y k0) ^ 2)
                ≤ 1 * (‖z_meas s y‖ ^ 2 * ‖mollify ker (h / r) (z_meas s) y‖ ^ 2) :=
                  mul_le_mul h3 h12 (by positivity) zero_le_one
              _ = ‖z_meas s y‖ ^ 2 * ‖mollify ker (h / r) (z_meas s) y‖ ^ 2 := one_mul _
          calc ∑ r0 : Fin 3, ∑ k0 : Fin 3, (F1 s y r0 k0) ^ 2
              ≤ ∑ _r0 : Fin 3, ∑ _k0 : Fin 3, (‖z_meas s y‖ ^ 2 * ‖mollify ker (h / r) (z_meas s) y‖ ^ 2) :=
                Finset.sum_le_sum fun r0 _ => Finset.sum_le_sum fun k0 _ => hterm r0 k0
            _ = 9 * (‖z_meas s y‖ ^ 2 * ‖mollify ker (h / r) (z_meas s) y‖ ^ 2) := by
                simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        have hpow := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          htsq (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 6)
        rw [Real.mul_rpow (by norm_num) (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
          Real.mul_rpow (sq_nonneg _) (sq_nonneg _),
          ← Real.rpow_natCast ‖z_meas s y‖ 2, ← Real.rpow_natCast ‖mollify ker (h / r) (z_meas s) y‖ 2,
          ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)] at hpow
        simp only [Nat.cast_ofNat] at hpow
        rw [show (2 : ℝ) * ((5 : ℝ) / 6) = (5 : ℝ) / 3 by ring] at hpow
        have hcs_pt : ‖z_meas s y‖ ^ ((5 : ℝ) / 3) * ‖mollify ker (h / r) (z_meas s) y‖ ^ ((5 : ℝ) / 3) ≤
            ‖z_meas s y‖ ^ ((10 : ℝ) / 3) + ‖mollify ker (h / r) (z_meas s) y‖ ^ ((10 : ℝ) / 3) := by
          have ha_sq : (‖z_meas s y‖ ^ ((5 : ℝ) / 3)) ^ 2 = ‖z_meas s y‖ ^ ((10 : ℝ) / 3) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
          have hb_sq : (‖mollify ker (h / r) (z_meas s) y‖ ^ ((5 : ℝ) / 3)) ^ 2 =
              ‖mollify ker (h / r) (z_meas s) y‖ ^ ((10 : ℝ) / 3) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
          nlinarith [sq_nonneg (‖z_meas s y‖ ^ ((5 : ℝ) / 3) - ‖mollify ker (h / r) (z_meas s) y‖ ^ ((5 : ℝ) / 3))]
        exact hpow.trans (mul_le_mul_of_nonneg_left hcs_pt (Real.rpow_nonneg (by norm_num) _))
      have hF1_int : IntegrableOn (fun y : Space3 => (tensorNormSq (F1 s y)) ^ ((5 : ℝ) / 6)) B2 := by
        have hmeas : AEStronglyMeasurable (fun y : Space3 => (tensorNormSq (F1 s y)) ^ ((5 : ℝ) / 6)) (volume.restrict B2) :=
          (((Finset.aestronglyMeasurable_sum Finset.univ fun r0 _ =>
            Finset.aestronglyMeasurable_sum Finset.univ fun k0 _ =>
              ((h1m r0 k0).aestronglyMeasurable.pow 2)).aemeasurable.pow_const ((5 : ℝ) / 6)).aestronglyMeasurable).restrict
        exact ((hz_B2.add hm_B2_int).const_mul (9 ^ ((5 : ℝ) / 6))).mono' hmeas
          (by filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
              have hnn_t : 0 ≤ tensorNormSq (F1 s y) :=
                Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
              rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn_t _)]
              exact hpt_F1 y hy)
      have hmono : ∫ y in B2, (tensorNormSq (F1 s y)) ^ ((5 : ℝ) / 6) ≤
          ∫ y in B2, 9 ^ ((5 : ℝ) / 6) * (‖z_meas s y‖ ^ ((10 : ℝ) / 3) + ‖mollify ker (h / r) (z_meas s) y‖ ^ ((10 : ℝ) / 3)) :=
        setIntegral_mono_on hF1_int ((hz_B2.add hm_B2_int).const_mul (9 ^ ((5 : ℝ) / 6)))
          measurableSet_ball hpt_F1
      rw [integral_const_mul, integral_add hz_B2 hm_B2_int] at hmono
      have hz_B2_le : ∫ y in B2, ‖z_meas s y‖ ^ ((10 : ℝ) / 3) ≤ g1 s :=
        setIntegral_mono_set hz103_s (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
          (Filter.Eventually.of_forall (Metric.ball_subset_ball (by linarith)))
      refine hmono.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by norm_num) _))
    have hpow_le := Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
      hp1_ball_le (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 5)
    have hsplit_rhs : (ns.C_CZ53 * (9 ^ ((5 : ℝ) / 6) * (2 * g1 s))) ^ ((3 : ℝ) / 5) =
        (ns.C_CZ53 * (9 ^ ((5 : ℝ) / 6) * 2)) ^ ((3 : ℝ) / 5) * (g1 s) ^ ((3 : ℝ) / 5) := by
      rw [show ns.C_CZ53 * (9 ^ ((5 : ℝ) / 6) * (2 * g1 s)) = (ns.C_CZ53 * (9 ^ ((5 : ℝ) / 6) * 2)) * g1 s by ring,
        Real.mul_rpow (by positivity [ns.C_CZ53_pos]) (setIntegral_nonneg measurableSet_ball fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)]
    rw [hsplit_rhs] at hpow_le
    calc ∫ y in Metric.ball (0 : Space3) R, |ns.rieszPressure (F1 s) y|
        ≤ V_R ^ ((2 : ℝ) / 5) * (∫ y in Metric.ball (0 : Space3) R, |ns.rieszPressure (F1 s) y| ^ ((5 : ℝ) / 3)) ^ ((3 : ℝ) / 5) := hhol
      _ ≤ V_R ^ ((2 : ℝ) / 5) * ((ns.C_CZ53 * (9 ^ ((5 : ℝ) / 6) * 2)) ^ ((3 : ℝ) / 5) * (g1 s) ^ ((3 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hVR_nn _)
      _ = V_R ^ ((2 : ℝ) / 5) * (ns.C_CZ53 * (9 ^ ((5 : ℝ) / 6) * 2)) ^ ((3 : ℝ) / 5) * (g1 s) ^ ((3 : ℝ) / 5) := by ring
  -- Piece 2 bound: `∀ s ∈ (σ, 1), ∫_{B_R} |ℛ(F2 s)| ≤ K2` (via `ns.rieszPressure_far` + dyadic shells!)
  have hB2 : ∀ s ∈ Set.Ioo σ 1, ∫ y in Metric.ball (0 : Space3) R, |ns.rieszPressure (F2 s) y| ≤ K2 := by
    intro s hs
    rcases hF_split_mem s hs with ⟨_, h2m, _, _, _, _⟩
    have hz_s : MemLp (z_meas s) 2 volume := (Lp.memLp (zH s).1).ae_eq (hzH_ae s ⟨hs.1.le, hs.2.le⟩)
    have hm_s : MemLp (mollify ker (h / r) (z_meas s)) 2 volume := (integral_mollify_sq_le ker hδ_pos hz_s).1
    have hfar_g : IntegrableOn (fun y : Space3 => ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (F2 s y))) B2ᶜ ∧
        ∫ y in B2ᶜ, ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (F2 s y)) ≤ A_nl / (1 - ρ_nl) := by
      have hmeas_norm3 : AEStronglyMeasurable (fun y : Space3 => ‖y‖ ^ (-(3 : ℝ))) (volume.restrict B2ᶜ) := by
        have hcont : ContinuousOn (fun y : Space3 => ‖y‖ ^ (-(3 : ℝ))) B2ᶜ :=
          continuous_norm.continuousOn.rpow_const fun y hy => Or.inl fun h0 => hy (by
            simp only [B2, Metric.mem_ball, dist_zero_right, h0]; positivity)
        exact hcont.aestronglyMeasurable (measurableSet_ball (x := (0 : Space3)) (ε := 2 * R)).compl
      have hmeas_g : AEStronglyMeasurable (fun y : Space3 => ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (F2 s y)))
          (volume.restrict B2ᶜ) :=
        hmeas_norm3.mul
          ((Real.continuous_sqrt.comp_aestronglyMeasurable (Finset.aestronglyMeasurable_sum Finset.univ fun r0 _ =>
            Finset.aestronglyMeasurable_sum Finset.univ fun k0 _ => ((h2m r0 k0).aestronglyMeasurable.pow 2))).restrict)
      refine integrableOn_compl_ball_of_dyadic_shells hR_pos (by dsimp [A_nl]; positivity)
        (Real.rpow_nonneg zero_le_two _) hρnl_lt1 hmeas_g
        (fun y => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.sqrt_nonneg _)) fun k => ?_
      let R1 : ℝ := (2 : ℝ) ^ (k + 1) * R
      let R2 : ℝ := (2 : ℝ) ^ (k + 2) * R
      have hR1_pos : 0 < R1 := by dsimp [R1]; positivity
      have hR2_ge1 : 1 ≤ R2 := by
        dsimp [R2]; have : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := one_le_pow₀ (by norm_num); nlinarith
      have hpt_sh : ∀ y ∈ Metric.ball (0 : Space3) R2 \ Metric.ball (0 : Space3) R1,
          ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (F2 s y)) ≤
            3 * R1 ^ (-(3 : ℝ)) * (‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖) := by
        intro y hy
        have hy_ge : R1 ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy.2
        have hny_le : ‖y‖ ^ (-(3 : ℝ)) ≤ R1 ^ (-(3 : ℝ)) := Real.rpow_le_rpow_of_nonpos hR1_pos hy_ge (by norm_num)
        have hta_le1 : t ^ a ≤ 1 := Real.rpow_le_one ht_pos.le ht1 ha_pos.le
        have htsq : tensorNormSq (F2 s y) ≤ (3 * (‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖)) ^ 2 := by
          unfold tensorNormSq
          have hterm : ∀ r0 k0 : Fin 3, (F2 s y r0 k0) ^ 2 ≤ (‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖) ^ 2 := by
            intro r0 k0; dsimp [F2]; split_ifs
            · rw [zero_pow (by norm_num)]; positivity
            · rw [mul_pow, outerProd, mul_pow, mul_pow]
              have h1 : (z_meas s y r0) ^ 2 ≤ ‖z_meas s y‖ ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z_meas s y) r0) 2
              have h2 : (mollify ker (h / r) (z_meas s) y k0) ^ 2 ≤ ‖mollify ker (h / r) (z_meas s) y‖ ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (mollify ker (h / r) (z_meas s) y) k0) 2
              have h3 : (t ^ a) ^ 2 ≤ 1 := by nlinarith [Real.rpow_nonneg ht_pos.le a]
              calc (t ^ a) ^ 2 * ((z_meas s y r0) ^ 2 * (mollify ker (h / r) (z_meas s) y k0) ^ 2)
                  ≤ 1 * (‖z_meas s y‖ ^ 2 * ‖mollify ker (h / r) (z_meas s) y‖ ^ 2) :=
                    mul_le_mul h3 (mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)) (by positivity) zero_le_one
                _ = ‖z_meas s y‖ ^ 2 * ‖mollify ker (h / r) (z_meas s) y‖ ^ 2 := one_mul _
          calc ∑ r0 : Fin 3, ∑ k0 : Fin 3, (F2 s y r0 k0) ^ 2
              ≤ ∑ _r0 : Fin 3, ∑ _k0 : Fin 3, (‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖) ^ 2 :=
                Finset.sum_le_sum fun r0 _ => Finset.sum_le_sum fun k0 _ => hterm r0 k0
            _ = (3 * (‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖)) ^ 2 := by
                simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        have hsq_le : Real.sqrt (tensorNormSq (F2 s y)) ≤ 3 * (‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * (‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖))]
          exact Real.sqrt_le_sqrt htsq
        calc ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (F2 s y))
            ≤ R1 ^ (-(3 : ℝ)) * (3 * (‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖)) :=
              mul_le_mul hny_le hsq_le (Real.sqrt_nonneg _) (Real.rpow_nonneg hR1_pos.le _)
          _ = 3 * R1 ^ (-(3 : ℝ)) * (‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖) := by ring
      have hdom_sh : IntegrableOn (fun y : Space3 => 3 * R1 ^ (-(3 : ℝ)) * (‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖))
          (Metric.ball (0 : Space3) R2 \ Metric.ball (0 : Space3) R1) :=
        ((integrable_mul_of_memLp_two hz_s.norm hm_s.norm).const_mul _).integrableOn
      have hsh_sub : Metric.ball (0 : Space3) R2 \ Metric.ball (0 : Space3) R1 ⊆ B2ᶜ := by
        intro y hy hmem; apply hy.2
        have h1 : (2 : ℝ) * R ≤ R1 := by
          dsimp [R1]; have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith
        exact Metric.ball_subset_ball h1 hmem
      have hsh_int : IntegrableOn (fun y : Space3 => ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (F2 s y)))
          (Metric.ball (0 : Space3) R2 \ Metric.ball (0 : Space3) R1) :=
        hdom_sh.mono' (hmeas_g.mono_measure (Measure.restrict_mono hsh_sub le_rfl))
          (by filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with y hy
              rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.sqrt_nonneg _))]
              exact hpt_sh y hy)
      refine ⟨hsh_int, ?_⟩
      have h1 := setIntegral_mono_on hsh_int hdom_sh (measurableSet_ball.diff measurableSet_ball) hpt_sh
      rw [integral_const_mul] at h1
      have h2 : ∫ y in Metric.ball (0 : Space3) R2 \ Metric.ball (0 : Space3) R1,
          ‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖ ≤
          ∫ y in Metric.ball (0 : Space3) R2, ‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖ :=
        setIntegral_mono_set (integrable_mul_of_memLp_two hz_s.norm hm_s.norm).integrableOn
          (Filter.Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (Filter.Eventually.of_forall Set.sdiff_subset)
      have hcs := setIntegral_ball_mul_le_sqrt (R := R2)
        (hz_s.norm.restrict (s := Metric.ball (0 : Space3) R2))
        (hm_s.norm.restrict (s := Metric.ball (0 : Space3) R2))
      simp_rw [abs_of_nonneg (norm_nonneg _)] at hcs
      have hnorm_z : Real.sqrt (∫ y in Metric.ball (0 : Space3) R2, ‖z_meas s y‖ ^ 2) ≤ M * R2 ^ d := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ M * R2 ^ d)]
        exact Real.sqrt_le_sqrt (hz_ball s ⟨hs.1.le, hs.2.le⟩ R2 hR2_ge1)
      have hR2_plus : R2 + h / r ≤ (2 : ℝ) ^ k * (5 * R) := by
        dsimp [R2]
        have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have h4 : (2 : ℝ) ^ (k + 2) * R = (2 : ℝ) ^ k * (4 * R) := by rw [pow_add]; ring
        have h1R : h / r ≤ (2 : ℝ) ^ k * R := calc h / r ≤ 1 := hδ_le1
          _ = 1 * 1 := by ring
          _ ≤ (2 : ℝ) ^ k * R := mul_le_mul h2k hR zero_le_one (by positivity)
        calc (2 : ℝ) ^ (k + 2) * R + h / r = (2 : ℝ) ^ k * (4 * R) + h / r := by rw [h4]
          _ ≤ (2 : ℝ) ^ k * (4 * R) + (2 : ℝ) ^ k * R := add_le_add le_rfl h1R
          _ = (2 : ℝ) ^ k * (5 * R) := by ring
      have hnorm_m : Real.sqrt (∫ y in Metric.ball (0 : Space3) R2, ‖mollify ker (h / r) (z_meas s) y‖ ^ 2) ≤
          M * ((2 : ℝ) ^ k * (5 * R)) ^ d := by
        have hm1 := integral_ball_mollify_sq_le ker hδ_pos (lt_of_lt_of_le one_pos hR2_ge1) 0 hz_s
        have hm2 : ∫ y in Metric.ball (0 : Space3) (R2 + h / r), ‖z_meas s y‖ ^ 2 ≤
            ∫ y in Metric.ball (0 : Space3) ((2 : ℝ) ^ k * (5 * R)), ‖z_meas s y‖ ^ 2 :=
          setIntegral_mono_set (hz_s.norm.integrable_sq).integrableOn
            (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            (Filter.Eventually.of_forall (Metric.ball_subset_ball hR2_plus))
        have hge5 : 1 ≤ (2 : ℝ) ^ k * (5 * R) := by
          have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          calc (1 : ℝ) = 1 * 1 := by ring
            _ ≤ (2 : ℝ) ^ k * (5 * R) := mul_le_mul h2k (by linarith [hR]) zero_le_one (by positivity)
        have hm3 := hz_ball s ⟨hs.1.le, hs.2.le⟩ ((2 : ℝ) ^ k * (5 * R)) hge5
        rw [← Real.sqrt_sq (by positivity : 0 ≤ M * ((2 : ℝ) ^ k * (5 * R)) ^ d)]
        exact Real.sqrt_le_sqrt ((hm1.trans hm2).trans hm3)
      have hcalc : 3 * R1 ^ (-(3 : ℝ)) * ((M * R2 ^ d) * (M * ((2 : ℝ) ^ k * (5 * R)) ^ d)) = A_nl * ρ_nl ^ k := by
        have hR1_eq : R1 = (2 : ℝ) ^ k * (2 * R) := by dsimp [R1]; rw [pow_succ]; ring
        have hR2_eq : R2 = (2 : ℝ) ^ k * (4 * R) := by dsimp [R2]; rw [pow_add]; ring
        rw [hR1_eq, hR2_eq, Real.mul_rpow (pow_nonneg zero_le_two k) (by positivity : 0 ≤ 2 * R),
          Real.mul_rpow (pow_nonneg zero_le_two k) (by positivity : 0 ≤ 4 * R),
          Real.mul_rpow (pow_nonneg zero_le_two k) (by positivity : 0 ≤ 5 * R)]
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos two_pos k
        have h2k_pow : ((2 : ℝ) ^ k) ^ (-(3 : ℝ)) * (((2 : ℝ) ^ k) ^ d * ((2 : ℝ) ^ k) ^ d) = ρ_nl ^ k := by
          rw [← Real.rpow_add h2k_pos, ← Real.rpow_add h2k_pos,
            ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
            show (k : ℝ) * (-(3 : ℝ) + (d + d)) = (4 * a - 2) * (k : ℝ) by dsimp [d]; ring,
            Real.rpow_mul zero_le_two, Real.rpow_natCast]
        dsimp [A_nl]
        calc 3 * (((2 : ℝ) ^ k) ^ (-(3 : ℝ)) * (2 * R) ^ (-(3 : ℝ))) *
              (M * (((2 : ℝ) ^ k) ^ d * (4 * R) ^ d) * (M * (((2 : ℝ) ^ k) ^ d * (5 * R) ^ d)))
            = (3 * (2 * R) ^ (-(3 : ℝ)) * (M * (4 * R) ^ d) * (M * (5 * R) ^ d)) *
              (((2 : ℝ) ^ k) ^ (-(3 : ℝ)) * (((2 : ℝ) ^ k) ^ d * ((2 : ℝ) ^ k) ^ d)) := by ring
          _ = A_nl * ρ_nl ^ k := by rw [h2k_pow]
      calc ∫ y in Metric.ball (0 : Space3) R2 \ Metric.ball (0 : Space3) R1,
              ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (F2 s y))
          ≤ 3 * R1 ^ (-(3 : ℝ)) * ∫ y in Metric.ball (0 : Space3) R2 \ Metric.ball (0 : Space3) R1,
              ‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖ := h1
        _ ≤ 3 * R1 ^ (-(3 : ℝ)) * ((M * R2 ^ d) * (M * ((2 : ℝ) ^ k * (5 * R)) ^ d)) :=
              mul_le_mul_of_nonneg_left (h2.trans (hcs.trans (mul_le_mul hnorm_z hnorm_m (Real.sqrt_nonneg _) (by positivity)))) (by positivity)
        _ = A_nl * ρ_nl ^ k := hcalc
    have hfar := ns.rieszPressure_far R (F2 s) hR_pos h2m
      (fun x hx r0 k0 => by change (if x ∉ Metric.ball (0 : Space3) (2 * R) then _ else 0) = 0; simp [hx]) hfar_g.1
    have hp2_int : IntegrableOn (fun y : Space3 => |ns.rieszPressure (F2 s) y|) (Metric.ball (0 : Space3) R) := by
      have hp2_m := (ns.rieszPressure_L53 (F2 s) h2m).1
      exact ((hp2_m.restrict (s := Metric.ball (0 : Space3) R)).integrable h153).norm
    have hmono := setIntegral_mono_ae_restrict hp2_int
      (integrableOn_const (hs := measure_ball_lt_top.ne) (C := ns.C_CZ_far * (A_nl / (1 - ρ_nl))))
      (by filter_upwards [hfar] with x hx
          exact hx.trans (mul_le_mul_of_nonneg_left hfar_g.2 ns.C_CZ_far_pos.le))
    rw [setIntegral_const, smul_eq_mul, Measure.real] at hmono
    exact hmono
  -- Piece 3 bound: `∀ s ∈ (σ, 1), ∫_{B_R} |ℛ(F3 s)| ≤ (K3 / 2) * (√s)⁻¹` (via `ns.rieszPressure_L2`)
  have hB3 : ∀ s ∈ Set.Ioo σ 1, ∫ y in Metric.ball (0 : Space3) R, |ns.rieszPressure (F3 s) y| ≤ (K3 / 2) * (Real.sqrt s)⁻¹ := by
    intro s hs
    have hs_pos : 0 < s := lt_trans hσ_pos hs.1
    have hsq_s : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
    have hts_pos : 0 < t * s := mul_pos ht_pos hs_pos
    have hts_le1 : t * s ≤ 1 := by nlinarith [hs.2, ht1]
    rcases hF_split_mem s hs with ⟨_, _, h3m, _, _, _⟩
    rcases ns.rieszPressure_L2 (F3 s) h3m with ⟨hp3_mem, hp3_bd⟩
    have hcs := setIntegral_ball_mul_le_sqrt (R := R)
      (hp3_mem.restrict (s := Metric.ball (0 : Space3) R)) (memLp_const (1 : ℝ))
    simp only [abs_one, mul_one, one_pow, setIntegral_const, smul_eq_mul, Measure.real] at hcs
    have hV_bdd : ∀ y : Space3, ‖V_res s y‖ ≤ CV / Real.sqrt s := fun y => by
      dsimp [V_res]; rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
      have h1 := (hCV_bd b (t * s) hts_pos hts_le1).2 (cfg.centers i + r • y)
      rw [Real.sqrt_mul ht_pos.le s] at h1
      calc r * ‖multiApproxProfile c θ cfg b (t * s) (cfg.centers i + r • y)‖
          ≤ r * (CV / (r * Real.sqrt s)) := mul_le_mul_of_nonneg_left h1 hr_pos.le
        _ = (r * r⁻¹) * (CV * (Real.sqrt s)⁻¹) := by rw [div_eq_mul_inv, mul_inv]; ring
        _ = CV / Real.sqrt s := by rw [mul_inv_cancel₀ hr_pos.ne', one_mul, div_eq_mul_inv]
    have hF3_L2 : ∫ y : Space3, tensorNormSq (F3 s y) ≤ (4 * CV ^ 2 * (M * (2 * R) ^ d) ^ 2) * ((Real.sqrt s)⁻¹) ^ 2 := by
      have hzero_out : ∀ y ∉ B2, tensorNormSq (F3 s y) = 0 := fun y hy => by
        unfold tensorNormSq; exact Finset.sum_eq_zero fun r0 _ => Finset.sum_eq_zero fun k0 _ => by simp [F3, hy]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
      have hpt : ∀ y ∈ B2, tensorNormSq (F3 s y) ≤ 4 * (CV / Real.sqrt s) ^ 2 * ‖z_meas s y‖ ^ 2 := by
        intro y hy
        unfold tensorNormSq
        have hstep : ∑ r0 : Fin 3, ∑ k0 : Fin 3, (F3 s y r0 k0) ^ 2 ≤
            2 * ∑ r0 : Fin 3, ∑ k0 : Fin 3, ((outerProd (z_meas s y) (V_res s y) r0 k0) ^ 2 +
              (outerProd (V_res s y) (z_meas s y) r0 k0) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r0 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k0 _ => ?_
          simp only [F3, hy, ↓reduceIte]; nlinarith [sq_nonneg (outerProd (z_meas s y) (V_res s y) r0 k0 - outerProd (V_res s y) (z_meas s y) r0 k0)]
        have houter_sum : ∀ u v : Space3, ∑ r0 : Fin 3, ∑ k0 : Fin 3, (outerProd u v r0 k0) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
          intro u v
          have hnorm : ∀ w : Space3, ‖w‖ ^ 2 = ∑ r0 : Fin 3, (w r0) ^ 2 := fun w => by
            rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun r0 _ => by rw [Real.norm_eq_abs, sq_abs]
          rw [hnorm u, hnorm v, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r0 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k0 _ => by unfold outerProd; ring
        have hsum_eq : ∑ r0 : Fin 3, ∑ k0 : Fin 3, ((outerProd (z_meas s y) (V_res s y) r0 k0) ^ 2 +
              (outerProd (V_res s y) (z_meas s y) r0 k0) ^ 2) = 2 * (‖z_meas s y‖ ^ 2 * ‖V_res s y‖ ^ 2) := by
          simp_rw [Finset.sum_add_distrib, houter_sum]; ring
        rw [hsum_eq] at hstep
        have hV2 : ‖V_res s y‖ ^ 2 ≤ (CV / Real.sqrt s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hV_bdd y) 2
        nlinarith [sq_nonneg ‖z_meas s y‖]
      have hz_s : MemLp (z_meas s) 2 volume := (Lp.memLp (zH s).1).ae_eq (hzH_ae s ⟨hs.1.le, hs.2.le⟩)
      have hF3_int : IntegrableOn (fun y : Space3 => tensorNormSq (F3 s y)) B2 :=
        (integrable_finsetSum _ fun r0 _ => integrable_finsetSum _ fun k0 _ =>
          ((h3m r0 k0).norm.integrable_sq).congr (Filter.Eventually.of_forall fun y => by
            dsimp only; rw [Real.norm_eq_abs, sq_abs])).integrableOn
      have hmono := setIntegral_mono_on hF3_int ((hz_s.norm.integrable_sq.const_mul _).integrableOn)
        measurableSet_ball hpt
      rw [integral_const_mul] at hmono
      have hz2 := hz_ball s ⟨hs.1.le, hs.2.le⟩ (2 * R) (by linarith)
      calc ∫ y in B2, tensorNormSq (F3 s y)
          ≤ 4 * (CV / Real.sqrt s) ^ 2 * ∫ y in B2, ‖z_meas s y‖ ^ 2 := hmono
        _ ≤ 4 * (CV / Real.sqrt s) ^ 2 * (M * (2 * R) ^ d) ^ 2 := mul_le_mul_of_nonneg_left hz2 (by positivity)
        _ = (4 * CV ^ 2 * (M * (2 * R) ^ d) ^ 2) * ((Real.sqrt s)⁻¹) ^ 2 := by rw [div_eq_mul_inv, mul_pow]; ring
    have hp3_ball : ∫ y in Metric.ball (0 : Space3) R, (ns.rieszPressure (F3 s) y) ^ 2 ≤
        (ns.C_CZ2 * (4 * CV ^ 2 * (M * (2 * R) ^ d) ^ 2)) * ((Real.sqrt s)⁻¹) ^ 2 := by
      have hp3_sq : Integrable (fun y : Space3 => (ns.rieszPressure (F3 s) y) ^ 2) volume :=
        (hp3_mem.norm.integrable_sq).congr (Filter.Eventually.of_forall fun y => by dsimp only; rw [Real.norm_eq_abs, sq_abs])
      calc ∫ y in Metric.ball (0 : Space3) R, (ns.rieszPressure (F3 s) y) ^ 2
          ≤ ∫ y : Space3, (ns.rieszPressure (F3 s) y) ^ 2 :=
            setIntegral_le_integral hp3_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        _ ≤ ns.C_CZ2 * ∫ y : Space3, tensorNormSq (F3 s y) := hp3_bd
        _ ≤ ns.C_CZ2 * ((4 * CV ^ 2 * (M * (2 * R) ^ d) ^ 2) * ((Real.sqrt s)⁻¹) ^ 2) :=
            mul_le_mul_of_nonneg_left hF3_L2 ns.C_CZ2_pos.le
        _ = (ns.C_CZ2 * (4 * CV ^ 2 * (M * (2 * R) ^ d) ^ 2)) * ((Real.sqrt s)⁻¹) ^ 2 := by ring
    have hsqrt3 := Real.sqrt_le_sqrt hp3_ball
    rw [Real.sqrt_mul (by positivity [ns.C_CZ2_pos]), Real.sqrt_sq (inv_nonneg.mpr hsq_s.le)] at hsqrt3
    calc ∫ y in Metric.ball (0 : Space3) R, |ns.rieszPressure (F3 s) y|
        ≤ Real.sqrt (∫ y in Metric.ball (0 : Space3) R, (ns.rieszPressure (F3 s) y) ^ 2) * Real.sqrt V_R := hcs
      _ ≤ (Real.sqrt (ns.C_CZ2 * (4 * CV ^ 2 * (M * (2 * R) ^ d) ^ 2)) * (Real.sqrt s)⁻¹) * Real.sqrt V_R :=
          mul_le_mul_of_nonneg_right hsqrt3 (Real.sqrt_nonneg _)
      _ = (K3 / 2) * (Real.sqrt s)⁻¹ := by dsimp [K3]; ring
  -- Piece 4 bound: `∀ s ∈ (σ, 1), ∫_{B_R} |ℛ(F4 s)| ≤ (K4 / 2) * (√s)⁻¹` (via `ns.rieszPressure_far` + dyadic shells!)
  have hB4 : ∀ s ∈ Set.Ioo σ 1, ∫ y in Metric.ball (0 : Space3) R, |ns.rieszPressure (F4 s) y| ≤ (K4 / 2) * (Real.sqrt s)⁻¹ := by
    intro s hs
    have hs_pos : 0 < s := lt_trans hσ_pos hs.1
    have hsq_s : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
    have hts_pos : 0 < t * s := mul_pos ht_pos hs_pos
    have hts_le1 : t * s ≤ 1 := by nlinarith [hs.2, ht1]
    rcases hF_split_mem s hs with ⟨_, _, _, h4m, _, _⟩
    have hz_s : MemLp (z_meas s) 2 volume := (Lp.memLp (zH s).1).ae_eq (hzH_ae s ⟨hs.1.le, hs.2.le⟩)
    have hV_bdd : ∀ y : Space3, ‖V_res s y‖ ≤ CV / Real.sqrt s := fun y => by
      dsimp [V_res]; rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
      have h1 := (hCV_bd b (t * s) hts_pos hts_le1).2 (cfg.centers i + r • y)
      rw [Real.sqrt_mul ht_pos.le s] at h1
      calc r * ‖multiApproxProfile c θ cfg b (t * s) (cfg.centers i + r • y)‖
          ≤ r * (CV / (r * Real.sqrt s)) := mul_le_mul_of_nonneg_left h1 hr_pos.le
        _ = (r * r⁻¹) * (CV * (Real.sqrt s)⁻¹) := by rw [div_eq_mul_inv, mul_inv]; ring
        _ = CV / Real.sqrt s := by rw [mul_inv_cancel₀ hr_pos.ne', one_mul, div_eq_mul_inv]
    have hfar_g : IntegrableOn (fun y : Space3 => ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (F4 s y))) B2ᶜ ∧
        ∫ y in B2ᶜ, ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (F4 s y)) ≤ (A_dr * (Real.sqrt s)⁻¹) / (1 - ρ_dr) := by
      have hmeas_norm3 : AEStronglyMeasurable (fun y : Space3 => ‖y‖ ^ (-(3 : ℝ))) (volume.restrict B2ᶜ) := by
        have hcont : ContinuousOn (fun y : Space3 => ‖y‖ ^ (-(3 : ℝ))) B2ᶜ :=
          continuous_norm.continuousOn.rpow_const fun y hy => Or.inl fun h0 => hy (by
            simp only [B2, Metric.mem_ball, dist_zero_right, h0]; positivity)
        exact hcont.aestronglyMeasurable (measurableSet_ball (x := (0 : Space3)) (ε := 2 * R)).compl
      have hmeas_g : AEStronglyMeasurable (fun y : Space3 => ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (F4 s y)))
          (volume.restrict B2ᶜ) :=
        hmeas_norm3.mul
          ((Real.continuous_sqrt.comp_aestronglyMeasurable (Finset.aestronglyMeasurable_sum Finset.univ fun r0 _ =>
            Finset.aestronglyMeasurable_sum Finset.univ fun k0 _ => ((h4m r0 k0).aestronglyMeasurable.pow 2))).restrict)
      refine integrableOn_compl_ball_of_dyadic_shells hR_pos (by dsimp [A_dr]; positivity)
        (Real.rpow_nonneg zero_le_two _) hρdr_lt1 hmeas_g
        (fun y => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.sqrt_nonneg _)) fun k => ?_
      let R1 : ℝ := (2 : ℝ) ^ (k + 1) * R
      let R2 : ℝ := (2 : ℝ) ^ (k + 2) * R
      have hR1_pos : 0 < R1 := by dsimp [R1]; positivity
      have hR2_pos : 0 < R2 := by dsimp [R2]; positivity
      have hR2_ge1 : 1 ≤ R2 := by
        dsimp [R2]; have : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := one_le_pow₀ (by norm_num); nlinarith
      have hpt_sh : ∀ y ∈ Metric.ball (0 : Space3) R2 \ Metric.ball (0 : Space3) R1,
          ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (F4 s y)) ≤
            6 * (CV / Real.sqrt s) * R1 ^ (-(3 : ℝ)) * ‖z_meas s y‖ := by
        intro y hy
        have hy_ge : R1 ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy.2
        have hny_le : ‖y‖ ^ (-(3 : ℝ)) ≤ R1 ^ (-(3 : ℝ)) := Real.rpow_le_rpow_of_nonpos hR1_pos hy_ge (by norm_num)
        have htsq : tensorNormSq (F4 s y) ≤ (6 * (CV / Real.sqrt s) * ‖z_meas s y‖) ^ 2 := by
          unfold tensorNormSq
          have hterm : ∀ r0 k0 : Fin 3, (F4 s y r0 k0) ^ 2 ≤ (2 * (CV / Real.sqrt s) * ‖z_meas s y‖) ^ 2 := by
            intro r0 k0; dsimp [F4]; split_ifs
            · rw [zero_pow (by norm_num)]; positivity
            · have ha1 : |z_meas s y r0| ≤ ‖z_meas s y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z_meas s y) r0
              have ha2 : |z_meas s y k0| ≤ ‖z_meas s y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z_meas s y) k0
              have hb1 : |V_res s y k0| ≤ CV / Real.sqrt s :=
                le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (V_res s y) k0) (hV_bdd y)
              have hb2 : |V_res s y r0| ≤ CV / Real.sqrt s :=
                le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (V_res s y) r0) (hV_bdd y)
              have habs : |outerProd (z_meas s y) (V_res s y) r0 k0 + outerProd (V_res s y) (z_meas s y) r0 k0| ≤
                  2 * (CV / Real.sqrt s) * ‖z_meas s y‖ := by
                have h1 : |outerProd (z_meas s y) (V_res s y) r0 k0| ≤ (CV / Real.sqrt s) * ‖z_meas s y‖ := by
                  unfold outerProd; rw [abs_mul, mul_comm]; exact mul_le_mul hb1 ha1 (abs_nonneg _) (by positivity)
                have h2 : |outerProd (V_res s y) (z_meas s y) r0 k0| ≤ (CV / Real.sqrt s) * ‖z_meas s y‖ := by
                  unfold outerProd; rw [abs_mul]; exact mul_le_mul hb2 ha2 (abs_nonneg _) (by positivity)
                linarith [abs_add_le (outerProd (z_meas s y) (V_res s y) r0 k0) (outerProd (V_res s y) (z_meas s y) r0 k0)]
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          calc ∑ r0 : Fin 3, ∑ k0 : Fin 3, (F4 s y r0 k0) ^ 2
              ≤ ∑ _r0 : Fin 3, ∑ _k0 : Fin 3, (2 * (CV / Real.sqrt s) * ‖z_meas s y‖) ^ 2 :=
                Finset.sum_le_sum fun r0 _ => Finset.sum_le_sum fun k0 _ => hterm r0 k0
            _ = (6 * (CV / Real.sqrt s) * ‖z_meas s y‖) ^ 2 := by
                simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        have hsq_le : Real.sqrt (tensorNormSq (F4 s y)) ≤ 6 * (CV / Real.sqrt s) * ‖z_meas s y‖ := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 6 * (CV / Real.sqrt s) * ‖z_meas s y‖)]
          exact Real.sqrt_le_sqrt htsq
        calc ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (F4 s y))
            ≤ R1 ^ (-(3 : ℝ)) * (6 * (CV / Real.sqrt s) * ‖z_meas s y‖) :=
              mul_le_mul hny_le hsq_le (Real.sqrt_nonneg _) (Real.rpow_nonneg hR1_pos.le _)
          _ = 6 * (CV / Real.sqrt s) * R1 ^ (-(3 : ℝ)) * ‖z_meas s y‖ := by ring
      have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space3) R2)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      have hdom_sh : IntegrableOn (fun y : Space3 => 6 * (CV / Real.sqrt s) * R1 ^ (-(3 : ℝ)) * ‖z_meas s y‖)
          (Metric.ball (0 : Space3) R2 \ Metric.ball (0 : Space3) R1) :=
        (((hz_s.norm.restrict (s := Metric.ball (0 : Space3) R2)).integrable one_le_two).const_mul _).mono_measure
          (Measure.restrict_mono Set.sdiff_subset le_rfl)
      have hsh_sub : Metric.ball (0 : Space3) R2 \ Metric.ball (0 : Space3) R1 ⊆ B2ᶜ := by
        intro y hy hmem; apply hy.2
        have h1 : (2 : ℝ) * R ≤ R1 := by
          dsimp [R1]; have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith
        exact Metric.ball_subset_ball h1 hmem
      have hsh_int : IntegrableOn (fun y : Space3 => ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (F4 s y)))
          (Metric.ball (0 : Space3) R2 \ Metric.ball (0 : Space3) R1) :=
        hdom_sh.mono' (hmeas_g.mono_measure (Measure.restrict_mono hsh_sub le_rfl))
          (by filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with y hy
              rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.sqrt_nonneg _))]
              exact hpt_sh y hy)
      refine ⟨hsh_int, ?_⟩
      have h1 := setIntegral_mono_on hsh_int hdom_sh (measurableSet_ball.diff measurableSet_ball) hpt_sh
      rw [integral_const_mul] at h1
      have h2 : ∫ y in Metric.ball (0 : Space3) R2 \ Metric.ball (0 : Space3) R1, ‖z_meas s y‖ ≤
          ∫ y in Metric.ball (0 : Space3) R2, ‖z_meas s y‖ :=
        setIntegral_mono_set ((hz_s.norm.restrict (s := Metric.ball (0 : Space3) R2)).integrable one_le_two)
          (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall Set.sdiff_subset)
      have hcs := setIntegral_ball_mul_le_sqrt (R := R2)
        (hz_s.norm.restrict (s := Metric.ball (0 : Space3) R2)) (memLp_const (1 : ℝ))
      simp only [abs_of_nonneg (norm_nonneg _), abs_one, mul_one, one_pow,
        setIntegral_const, smul_eq_mul, Measure.real] at hcs
      have hnorm_z : Real.sqrt (∫ y in Metric.ball (0 : Space3) R2, ‖z_meas s y‖ ^ 2) ≤ M * R2 ^ d := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ M * R2 ^ d)]
        exact Real.sqrt_le_sqrt (hz_ball s ⟨hs.1.le, hs.2.le⟩ R2 hR2_ge1)
      have hvol_R2 : (volume (Metric.ball (0 : Space3) R2)).toReal = V_1 * R2 ^ 3 := by
        dsimp [V_1]
        rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
        simp only [Fintype.card_fin, Nat.cast_ofNat, ENNReal.ofReal_one, one_pow, one_mul]
        rw [ENNReal.toReal_mul, ← ENNReal.ofReal_pow hR2_pos.le, ENNReal.toReal_ofReal (pow_nonneg hR2_pos.le 3), mul_comm]
      rw [hvol_R2] at hcs
      have hcalc : 6 * (CV / Real.sqrt s) * R1 ^ (-(3 : ℝ)) * (M * R2 ^ d * Real.sqrt (V_1 * R2 ^ 3)) =
          A_dr * (Real.sqrt s)⁻¹ * ρ_dr ^ k := by
        have hR1_eq : R1 = (2 : ℝ) ^ k * (2 * R) := by dsimp [R1]; rw [pow_succ]; ring
        have hR2_eq : R2 = (2 : ℝ) ^ k * (4 * R) := by dsimp [R2]; rw [pow_add]; ring
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos two_pos k
        rw [hR1_eq, hR2_eq, Real.mul_rpow h2k_pos.le (by positivity : 0 ≤ 2 * R),
          Real.mul_rpow h2k_pos.le (by positivity : 0 ≤ 4 * R), mul_pow,
          show V_1 * (((2 : ℝ) ^ k) ^ 3 * (4 * R) ^ 3) = ((2 : ℝ) ^ k) ^ 3 * (V_1 * (4 * R) ^ 3) by ring,
          Real.sqrt_mul (pow_nonneg h2k_pos.le 3)]
        have hsq3 : Real.sqrt (((2 : ℝ) ^ k) ^ 3) = ((2 : ℝ) ^ k) ^ ((3 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ k) 3, ← Real.rpow_mul h2k_pos.le]; congr 1; ring
        rw [hsq3]
        have h2k_pow : ((2 : ℝ) ^ k) ^ (-(3 : ℝ)) * (((2 : ℝ) ^ k) ^ d * ((2 : ℝ) ^ k) ^ ((3 : ℝ) / 2)) = ρ_dr ^ k := by
          rw [← Real.rpow_add h2k_pos, ← Real.rpow_add h2k_pos,
            ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
            show (k : ℝ) * (-(3 : ℝ) + (d + 3 / 2)) = (2 * a - 1) * (k : ℝ) by dsimp [d]; ring,
            Real.rpow_mul zero_le_two, Real.rpow_natCast]
        dsimp [A_dr]
        rw [div_eq_mul_inv]
        calc 6 * (CV * (Real.sqrt s)⁻¹) * (((2 : ℝ) ^ k) ^ (-(3 : ℝ)) * (2 * R) ^ (-(3 : ℝ))) *
              (M * (((2 : ℝ) ^ k) ^ d * (4 * R) ^ d) * (((2 : ℝ) ^ k) ^ ((3 : ℝ) / 2) * Real.sqrt (V_1 * (4 * R) ^ 3)))
            = (6 * CV * (2 * R) ^ (-(3 : ℝ)) * Real.sqrt (V_1 * (4 * R) ^ 3) * (M * (4 * R) ^ d)) *
              (Real.sqrt s)⁻¹ * (((2 : ℝ) ^ k) ^ (-(3 : ℝ)) * (((2 : ℝ) ^ k) ^ d * ((2 : ℝ) ^ k) ^ ((3 : ℝ) / 2))) := by ring
          _ = A_dr * (Real.sqrt s)⁻¹ * ρ_dr ^ k := by rw [h2k_pow]
      calc ∫ y in Metric.ball (0 : Space3) R2 \ Metric.ball (0 : Space3) R1,
              ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (F4 s y))
          ≤ 6 * (CV / Real.sqrt s) * R1 ^ (-(3 : ℝ)) * ∫ y in Metric.ball (0 : Space3) R2 \ Metric.ball (0 : Space3) R1, ‖z_meas s y‖ := h1
        _ ≤ 6 * (CV / Real.sqrt s) * R1 ^ (-(3 : ℝ)) * (M * R2 ^ d * Real.sqrt (V_1 * R2 ^ 3)) :=
              mul_le_mul_of_nonneg_left (h2.trans (hcs.trans (mul_le_mul_of_nonneg_right hnorm_z (Real.sqrt_nonneg _)))) (by positivity)
        _ = A_dr * (Real.sqrt s)⁻¹ * ρ_dr ^ k := hcalc
    have hfar := ns.rieszPressure_far R (F4 s) hR_pos h4m
      (fun x hx r0 k0 => by change (if x ∉ Metric.ball (0 : Space3) (2 * R) then _ else 0) = 0; simp [hx]) hfar_g.1
    have hp4_int : IntegrableOn (fun y : Space3 => |ns.rieszPressure (F4 s) y|) (Metric.ball (0 : Space3) R) :=
      (((ns.rieszPressure_L53 (F4 s) h4m).1.restrict (s := Metric.ball (0 : Space3) R)).integrable h153).norm
    have hmono := setIntegral_mono_ae_restrict hp4_int
      (integrableOn_const (hs := measure_ball_lt_top.ne) (C := ns.C_CZ_far * ((A_dr * (Real.sqrt s)⁻¹) / (1 - ρ_dr))))
      (by filter_upwards [hfar] with x hx
          exact hx.trans (mul_le_mul_of_nonneg_left hfar_g.2 ns.C_CZ_far_pos.le))
    rw [setIntegral_const, smul_eq_mul, Measure.real] at hmono
    refine hmono.trans (le_of_eq ?_)
    dsimp [K4]; ring
  -- Piece 5 bound: `∀ s ∈ (σ, 1), ∫_{B_R} |ℛ(F5 s)| ≤ K5` (via `ns.rieszPressure_L2` + `multiDefectTensor_uniform_L2_bound`)
  have hB5 : ∀ s ∈ Set.Ioo σ 1, ∫ y in Metric.ball (0 : Space3) R, |ns.rieszPressure (F5 s) y| ≤ K5 := by
    intro s hs
    have hts_pos : 0 < t * s := mul_pos ht_pos (lt_trans hσ_pos hs.1)
    have hts_le1 : t * s ≤ 1 := by nlinarith [hs.2, ht1]
    rcases hF_split_mem s hs with ⟨_, _, _, _, h5m, _⟩
    rcases ns.rieszPressure_L2 (F5 s) h5m with ⟨hp5_mem, hp5_bd⟩
    have hcs := setIntegral_ball_mul_le_sqrt (R := R)
      (hp5_mem.restrict (s := Metric.ball (0 : Space3) R)) (memLp_const (1 : ℝ))
    simp only [abs_one, mul_one, one_pow, setIntegral_const, smul_eq_mul, Measure.real] at hcs
    have hF5_L2 : ∫ y : Space3, tensorNormSq (F5 s y) ≤ CD := by
      have hrew : (fun y : Space3 => tensorNormSq (F5 s y)) =
          fun y => (t ^ (1 - a)) ^ 2 * tensorNormSq (multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y)) := by
        funext y; unfold tensorNormSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r0 _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k0 _ => by dsimp [F5, D_res]; ring
      rw [hrew, integral_const_mul,
        integral_comp_add_smul_space3 (cfg.centers i) hr_pos (fun x => tensorNormSq (multiDefectTensor c θ cfg b (t * s) x)),
        smul_eq_mul, ← mul_assoc]
      have hcoeff : (t ^ (1 - a)) ^ 2 * r ^ (-(3 : ℝ)) ≤ 1 := by
        have h1 : (t ^ (1 - a)) ^ 2 * r ^ (-(3 : ℝ)) = t ^ ((1 : ℝ) / 2 - 2 * a) := by
          dsimp [r]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht_pos.le, Real.sqrt_eq_rpow,
            ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos]; congr 1; ring
        rw [h1]; exact Real.rpow_le_one ht_pos.le ht1 (by linarith)
      have hCD_s := (hCD_bd b (t * s) hts_pos hts_le1).2
      have hnn : 0 ≤ ∫ x : Space3, tensorNormSq (multiDefectTensor c θ cfg b (t * s) x) :=
        integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    have hp5_ball : ∫ y in Metric.ball (0 : Space3) R, (ns.rieszPressure (F5 s) y) ^ 2 ≤ ns.C_CZ2 * CD := by
      have hp5_sq : Integrable (fun y : Space3 => (ns.rieszPressure (F5 s) y) ^ 2) volume :=
        (hp5_mem.norm.integrable_sq).congr (Filter.Eventually.of_forall fun y => by dsimp only; rw [Real.norm_eq_abs, sq_abs])
      exact ((setIntegral_le_integral hp5_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans hp5_bd).trans
        (mul_le_mul_of_nonneg_left hF5_L2 ns.C_CZ2_pos.le)
    calc ∫ y in Metric.ball (0 : Space3) R, |ns.rieszPressure (F5 s) y|
        ≤ Real.sqrt (∫ y in Metric.ball (0 : Space3) R, (ns.rieszPressure (F5 s) y) ^ 2) * Real.sqrt V_R := hcs
      _ ≤ Real.sqrt (ns.C_CZ2 * CD) * Real.sqrt V_R := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hp5_ball) (Real.sqrt_nonneg _)
      _ = K5 := by dsimp [K5]; ring
  -- Combine all 5 pieces for a.e. `s ∈ (σ, 1)` and integrate over `s ∈ (s1, s2)`!
  have hsub_Ioo : Set.Ioo s1 s2 ⊆ Set.Ioo σ 1 := Set.Ioo_subset_Ioo hs1.1 hs2.2
  have hp_int_s12 : Integrable (fun sy : ℝ × Space3 => |p_res sy.1 sy.2|)
      ((volume.restrict (Set.Ioo s1 s2)).prod (volume.restrict (Metric.ball (0 : Space3) R))) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioo s1 s2)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    have : IsFiniteMeasure ((volume.restrict (Set.Ioo s1 s2)).prod (volume.restrict (Metric.ball (0 : Space3) R))) :=
      inferInstance
    exact ((hp_mem.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_Ioo le_rfl) Measure.restrict_le_self)).integrable one_le_two).norm
  have hslice_le : ∀ᵐ s ∂(volume.restrict (Set.Ioo s1 s2)),
      ∫ y in Metric.ball (0 : Space3) R, |p_res s y| ≤
        V_R ^ ((2 : ℝ) / 5) * (ns.C_CZ53 * (9 ^ ((5 : ℝ) / 6) * 2)) ^ ((3 : ℝ) / 5) * (g1 s) ^ ((3 : ℝ) / 5)
        + (K2 + K5) + ((K3 / 2 + K4 / 2) * (Real.sqrt s)⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hsub_Ioo hp_tri_ae,
      ae_restrict_of_ae_restrict_of_subset hsub_Ioo hB1,
      hp_int_s12.prod_right_ae] with s hs htri h1 hp_s_int
    have hs_big : s ∈ Set.Ioo σ 1 := hsub_Ioo hs
    rcases hF_split_mem s hs_big with ⟨h1m, h2m, h3m, h4m, h5m, _⟩
    have hi1 : IntegrableOn (fun y => |ns.rieszPressure (F1 s) y|) (Metric.ball (0 : Space3) R) :=
      (((ns.rieszPressure_L53 (F1 s) h1m).1.restrict (s := Metric.ball (0 : Space3) R)).integrable h153).norm
    have hi2 : IntegrableOn (fun y => |ns.rieszPressure (F2 s) y|) (Metric.ball (0 : Space3) R) :=
      (((ns.rieszPressure_L53 (F2 s) h2m).1.restrict (s := Metric.ball (0 : Space3) R)).integrable h153).norm
    have hi3 : IntegrableOn (fun y => |ns.rieszPressure (F3 s) y|) (Metric.ball (0 : Space3) R) :=
      (((ns.rieszPressure_L2 (F3 s) h3m).1.restrict (s := Metric.ball (0 : Space3) R)).integrable one_le_two).norm
    have hi4 : IntegrableOn (fun y => |ns.rieszPressure (F4 s) y|) (Metric.ball (0 : Space3) R) :=
      (((ns.rieszPressure_L53 (F4 s) h4m).1.restrict (s := Metric.ball (0 : Space3) R)).integrable h153).norm
    have hi5 : IntegrableOn (fun y => |ns.rieszPressure (F5 s) y|) (Metric.ball (0 : Space3) R) :=
      (((ns.rieszPressure_L2 (F5 s) h5m).1.restrict (s := Metric.ball (0 : Space3) R)).integrable one_le_two).norm
    have hsum_int : IntegrableOn (fun y => |ns.rieszPressure (F1 s) y| + |ns.rieszPressure (F2 s) y| +
        |ns.rieszPressure (F3 s) y| + |ns.rieszPressure (F4 s) y| + |ns.rieszPressure (F5 s) y|) (Metric.ball (0 : Space3) R) :=
      (((hi1.add hi2).add hi3).add hi4).add hi5
    have hstep := setIntegral_mono_ae_restrict hp_s_int hsum_int (ae_restrict_of_ae htri)
    have h12' : IntegrableOn (fun y => |ns.rieszPressure (F1 s) y| + |ns.rieszPressure (F2 s) y|) (Metric.ball (0 : Space3) R) := hi1.add hi2
    have h123' : IntegrableOn (fun y => |ns.rieszPressure (F1 s) y| + |ns.rieszPressure (F2 s) y| + |ns.rieszPressure (F3 s) y|) (Metric.ball (0 : Space3) R) := h12'.add hi3
    have h1234' : IntegrableOn (fun y => |ns.rieszPressure (F1 s) y| + |ns.rieszPressure (F2 s) y| + |ns.rieszPressure (F3 s) y| + |ns.rieszPressure (F4 s) y|) (Metric.ball (0 : Space3) R) := h123'.add hi4
    rw [integral_add h1234' hi5, integral_add h123' hi4, integral_add h12' hi3, integral_add hi1 hi2] at hstep
    linarith [h1, hB2 s hs_big, hB3 s hs_big, hB4 s hs_big, hB5 s hs_big]
  have : IsFiniteMeasure (volume.restrict (Set.Ioo s1 s2)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hg1_s12 : IntegrableOn g1 (Set.Ioo s1 s2) := hg1_int.mono_set hsub_Ioo
  have hg1_35_int : IntegrableOn (fun s => (g1 s) ^ ((3 : ℝ) / 5)) (Set.Ioo s1 s2) := by
    have h1 : IntegrableOn (fun s => g1 s + 1) (Set.Ioo s1 s2) := hg1_s12.add (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    refine h1.mono' (hg1_s12.aestronglyMeasurable.aemeasurable.pow_const ((3 : ℝ) / 5)).aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
    have hg_nn : 0 ≤ g1 s := setIntegral_nonneg measurableSet_ball fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hg_nn _)]
    by_cases hle1 : g1 s ≤ 1
    · exact (Real.rpow_le_one hg_nn hle1 (by norm_num)).trans (by linarith)
    · push Not at hle1
      exact (Real.rpow_le_rpow_of_exponent_le hle1.le (by norm_num : ((3 : ℝ) / 5) ≤ 1)).trans (by rw [Real.rpow_one]; linarith)
  have hinv_sq := setIntegral_inv_sqrt_le (le_trans hσ_pos.le hs1.1) h12
  have hrhs_int1 : IntegrableOn (fun s => V_R ^ ((2 : ℝ) / 5) * (ns.C_CZ53 * (9 ^ ((5 : ℝ) / 6) * 2)) ^ ((3 : ℝ) / 5) * (g1 s) ^ ((3 : ℝ) / 5)) (Set.Ioo s1 s2) :=
    hg1_35_int.const_mul _
  have hrhs_int2 : IntegrableOn (fun _ : ℝ => K2 + K5) (Set.Ioo s1 s2) := integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hrhs_int3 : IntegrableOn (fun s : ℝ => (K3 / 2 + K4 / 2) * (Real.sqrt s)⁻¹) (Set.Ioo s1 s2) := hinv_sq.1.const_mul _
  have htot_mono : ∫ s in Set.Ioo s1 s2, ∫ y in Metric.ball (0 : Space3) R, |p_res s y| ≤
      ∫ s in Set.Ioo s1 s2,
        (V_R ^ ((2 : ℝ) / 5) * (ns.C_CZ53 * (9 ^ ((5 : ℝ) / 6) * 2)) ^ ((3 : ℝ) / 5) * (g1 s) ^ ((3 : ℝ) / 5)
        + (K2 + K5) + (K3 / 2 + K4 / 2) * (Real.sqrt s)⁻¹) :=
    integral_mono_ae hp_int_s12.integral_prod_left ((hrhs_int1.add hrhs_int2).add hrhs_int3) hslice_le
  have h12_r : IntegrableOn (fun s => V_R ^ ((2 : ℝ) / 5) * (ns.C_CZ53 * (9 ^ ((5 : ℝ) / 6) * 2)) ^ ((3 : ℝ) / 5) * (g1 s) ^ ((3 : ℝ) / 5) + (K2 + K5)) (Set.Ioo s1 s2) :=
    hrhs_int1.add hrhs_int2
  rw [integral_add h12_r hrhs_int3, integral_add hrhs_int1 hrhs_int2,
    integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real,
    Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr h12)] at htot_mono
  -- Bound the `(g1 s)^{3/5}` integral by 1D Hölder!
  have hhol_t := integral_rpow_three_fifths_le (μ := volume.restrict (Set.Ioo s1 s2))
    (f := g1) (fun _ => setIntegral_nonneg measurableSet_ball fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hg1_s12
  rw [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr h12)] at hhol_t
  have hg1_le_GN : ∫ s in Set.Ioo s1 s2, g1 s ≤ C_GN_tot :=
    (setIntegral_mono_set hg1_int (Filter.Eventually.of_forall fun _ =>
      setIntegral_nonneg measurableSet_ball fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      (Filter.Eventually.of_forall hsub_Ioo)).trans hGN_bd
  have hterm1 : V_R ^ ((2 : ℝ) / 5) * (ns.C_CZ53 * (9 ^ ((5 : ℝ) / 6) * 2)) ^ ((3 : ℝ) / 5) *
      ∫ s in Set.Ioo s1 s2, (g1 s) ^ ((3 : ℝ) / 5) ≤ K1 * (s2 - s1) ^ ((2 : ℝ) / 5) := by
    have h1 := mul_le_mul_of_nonneg_left (hhol_t.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioo fun _ _ =>
        setIntegral_nonneg measurableSet_ball fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hg1_le_GN (by norm_num))
      (Real.rpow_nonneg (sub_nonneg.mpr h12) _)))
      (by positivity [ns.C_CZ53_pos] : 0 ≤ V_R ^ ((2 : ℝ) / 5) * (ns.C_CZ53 * (9 ^ ((5 : ℝ) / 6) * 2)) ^ ((3 : ℝ) / 5))
    refine h1.trans (le_of_eq ?_)
    dsimp [K1, C_53]
    have hmul_c : (ns.C_CZ53 * (9 ^ ((5 : ℝ) / 6) * (2 * C_GN_tot))) ^ ((3 : ℝ) / 5) =
        (ns.C_CZ53 * (9 ^ ((5 : ℝ) / 6) * 2)) ^ ((3 : ℝ) / 5) * C_GN_tot ^ ((3 : ℝ) / 5) := by
      rw [show ns.C_CZ53 * (9 ^ ((5 : ℝ) / 6) * (2 * C_GN_tot)) = (ns.C_CZ53 * (9 ^ ((5 : ℝ) / 6) * 2)) * C_GN_tot by ring,
        Real.mul_rpow (by positivity [ns.C_CZ53_pos]) (by dsimp [C_GN_tot, E_GN]; positivity [ns.C_GN_pos])]
    rw [hmul_c]; ring
  have hterm3 : (K3 / 2 + K4 / 2) * ∫ s in Set.Ioo s1 s2, (Real.sqrt s)⁻¹ ≤ (K3 + K4) * Real.sqrt (s2 - s1) := by
    have hK34_nn : 0 ≤ K3 / 2 + K4 / 2 := by
      have h3 : 0 ≤ K3 := by dsimp [K3]; positivity
      have h4 : 0 ≤ K4 := by dsimp [K4, A_dr]; exact mul_nonneg zero_le_two (mul_nonneg hVR_nn (mul_nonneg ns.C_CZ_far_pos.le (div_nonneg (by positivity) (by linarith))))
      linarith
    calc (K3 / 2 + K4 / 2) * ∫ s in Set.Ioo s1 s2, (Real.sqrt s)⁻¹
        ≤ (K3 / 2 + K4 / 2) * (2 * Real.sqrt (s2 - s1)) := mul_le_mul_of_nonneg_left hinv_sq.2 hK34_nn
      _ = (K3 + K4) * Real.sqrt (s2 - s1) := by ring
  have hK1_nn : 0 ≤ K1 := by dsimp [K1, C_53, C_GN_tot, E_GN]; positivity [ns.C_CZ53_pos, ns.C_GN_pos]
  have hK2_nn : 0 ≤ K2 := by dsimp [K2, A_nl]; exact mul_nonneg hVR_nn (mul_nonneg ns.C_CZ_far_pos.le (div_nonneg (by positivity) (by linarith)))
  have hK3_nn : 0 ≤ K3 := by dsimp [K3]; positivity
  have hK4_nn : 0 ≤ K4 := by dsimp [K4, A_dr]; exact mul_nonneg zero_le_two (mul_nonneg hVR_nn (mul_nonneg ns.C_CZ_far_pos.le (div_nonneg (by positivity) (by linarith))))
  have hK5_nn : 0 ≤ K5 := by dsimp [K5]; positivity
  have hsub_nn : 0 ≤ s2 - s1 := sub_nonneg.mpr h12
  have hsq_nn : 0 ≤ Real.sqrt (s2 - s1) := Real.sqrt_nonneg _
  have hrp_nn : 0 ≤ (s2 - s1) ^ ((2 : ℝ) / 5) := Real.rpow_nonneg hsub_nn _
  dsimp [C_p]
  nlinarith

set_option maxHeartbeats 800000 in
/-- Uniform equicontinuity of `s ↦ ∫ y, inner ℝ (z_meas s y) (η y)` on `[ε / t, 1]` for every
`η : Space3 → Space3` with `IsSmoothCompactVec η`, uniformly over all bootstrap-bounded solutions. -/
lemma rescaled_equicontinuity
    (c : CIJPProfileData) (ns : MollifiedNSFacts)
    {a : ℝ} (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (i : Fin m)
    {M : ℝ} (hM : 0 < M) (η : Space3 → Space3) (hη : IsSmoothCompactVec η) :
    ∃ C_eq : ℝ, 0 < C_eq ∧
      ∀ (b : Fin m → Set.Icc (-1 : ℝ) 1) (ε h t : ℝ)
        (w0 : EnergySpace) (w : ℝ → EnergySpace)
        (gradW : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ)
        (zH : ℝ → EnergySpace) (z_meas : ℝ → Space3 → Space3),
        0 < ε → ε < t → t ≤ 1 → 0 < h → h ≤ Real.sqrt ε →
        IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b) w0 ε h w gradW p →
        supCenteredEnergy w gradW (cfg.centers i) a ε t ≤ M ^ 2 →
        ContinuousOn zH (Set.Icc (ε / t) 1) →
        AEStronglyMeasurable (fun sy : ℝ × Space3 => z_meas sy.1 sy.2)
          ((volume.restrict (Set.Ioo (ε / t) 1)).prod (volume : Measure Space3)) →
        (∀ s ∈ Set.Icc (ε / t) 1, z_meas s =ᵐ[volume] fun y => (Real.sqrt t) ^ (1 - 2 * a) • (w (t * s)).1 (cfg.centers i + Real.sqrt t • y)) →
        (∀ s ∈ Set.Icc (ε / t) 1, ((zH s).1 : Space3 → Space3) =ᵐ[volume] z_meas s) →
        (∀ k : Fin 3, MemLp (fun sy : ℝ × Space3 => (Real.sqrt t) ^ (2 - 2 * a) • gradW (t * sy.1) (cfg.centers i + Real.sqrt t • sy.2) k) 2
          ((volume.restrict (Set.Ioo (ε / t) 1)).prod (volume : Measure Space3))) →
        (∀ᵐ s ∂(volume.restrict (Set.Ioo (ε / t) 1)),
          ∀ k : Fin 3, ∀ ψ : Space3 → Space3, IsSmoothCompactVec ψ →
            ∫ y : Space3, inner ℝ ((Real.sqrt t) ^ (2 - 2 * a) • gradW (t * s) (cfg.centers i + Real.sqrt t • y) k) (ψ y) =
              -(∫ y : Space3, inner ℝ (z_meas s y) (partialDerivVec k ψ y))) →
        (let F_res : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y r0 k0 =>
            t ^ a * outerProd (z_meas s y) (mollify ker (h / Real.sqrt t) (z_meas s) y) r0 k0
            + outerProd (z_meas s y) (Real.sqrt t • multiApproxProfile c θ cfg b (t * s) (cfg.centers i + Real.sqrt t • y)) r0 k0
            + outerProd (Real.sqrt t • multiApproxProfile c θ cfg b (t * s) (cfg.centers i + Real.sqrt t • y)) (z_meas s y) r0 k0
            + t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + Real.sqrt t • y) r0 k0;
          (∀ r0 k0 : Fin 3, MemLp (fun sy : ℝ × Space3 => F_res sy.1 sy.2 r0 k0) 2
            ((volume.restrict (Set.Ioo (ε / t) 1)).prod (volume : Measure Space3))) ∧
          MemLp (fun sy : ℝ × Space3 => (Real.sqrt t) ^ (2 - 2 * a) * p (t * sy.1) (cfg.centers i + Real.sqrt t • sy.2)) 2
            ((volume.restrict (Set.Ioo (ε / t) 1)).prod (volume : Measure Space3)) ∧
          (∀ ψ : ℝ × Space3 → Space3, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
            tsupport ψ ⊆ Set.Ioo (ε / t) 1 ×ˢ (Set.univ : Set Space3) →
            ∫ s in Set.Ioo (ε / t) 1, ∫ y : Space3,
              (-inner ℝ (z_meas s y) (timeDerivVec ψ s y + laplacianVec (fun u => ψ (s, u)) y)
               - ∑ r0 : Fin 3, ∑ k0 : Fin 3, F_res s y r0 k0 * partialDerivScalar k0 (fun u => ψ (s, u) r0) y
               - ((Real.sqrt t) ^ (2 - 2 * a) * p (t * s) (cfg.centers i + Real.sqrt t • y)) * divVec (fun u => ψ (s, u)) y) = 0) ∧
          (∀ᵐ s ∂(volume.restrict (Set.Ioo (ε / t) 1)),
            (fun y => (Real.sqrt t) ^ (2 - 2 * a) * p (t * s) (cfg.centers i + Real.sqrt t • y)) =ᵐ[volume]
              ns.rieszPressure (F_res s))) →
        ∀ s1 ∈ Set.Icc (ε / t) 1, ∀ s2 ∈ Set.Icc (ε / t) 1,
          |(∫ y : Space3, inner ℝ (z_meas s2 y) (η y)) - (∫ y : Space3, inner ℝ (z_meas s1 y) (η y))| ≤
            C_eq * (|s2 - s1| + Real.sqrt |s2 - s1| + |s2 - s1| ^ ((2 : ℝ) / 5)) := by
  have ha_pos : 0 < a := lt_trans (by linarith [c.lam_bounds.1]) ha1
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  obtain ⟨R0, hR0⟩ := hη.2.isCompact.isBounded.subset_closedBall (0 : Space3)
  let R : ℝ := max R0 1 + 1
  have hR_ge1 : 1 ≤ R := by dsimp [R]; linarith [le_max_right R0 1]
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos hR_ge1
  have hη_ball : tsupport η ⊆ Metric.ball (0 : Space3) R :=
    hR0.trans ((Metric.closedBall_subset_closedBall (le_max_left R0 1)).trans
      (Metric.closedBall_subset_ball (by dsimp [R]; linarith)))
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space3) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let V_R : ℝ := (volume (Metric.ball (0 : Space3) R)).toReal
  have hVR_nn : 0 ≤ V_R := ENNReal.toReal_nonneg
  rcases rescaled_pressure_ball_bound c ns ha1 ha2 θ ker cfg i hM hR_ge1 with ⟨Cp, hCp, hCp_bd⟩
  rcases multiApproxProfile_memLp2_and_bdd c θ cfg with ⟨CV, hCV, hCV_bd⟩
  rcases multiDefectTensor_uniform_L2_bound c θ cfg with ⟨CD, hCD, hCD_bd⟩
  -- Uniform `L^∞` bounds on `Δ η`, `∂_k η_r`, and `div η` over `closedBall 0 R`
  have hpart_cd : ∀ r0 k0 : Fin 3, ContDiff ℝ ∞ (fun y => partialDerivScalar k0 (fun z => η z r0) y) :=
    fun r0 k0 => (ContinuousLinearMap.apply ℝ ℝ (basis3 k0)).contDiff.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) r0).contDiff.comp hη.1).fderiv_right (m := ∞) (by simp))
  have hlap_cd : ContDiff ℝ ∞ (laplacianVec η) := by
    have hcomp : ∀ r0 : Fin 3, ContDiff ℝ ∞ (fun x => laplacianVec η x r0) := fun r0 => by
      have hfun : (fun x : Space3 => laplacianVec η x r0) =
          fun x => ∑ k0 : Fin 3, partialDerivScalar k0 (fun y => partialDerivScalar k0 (fun z => η z r0) y) x := rfl
      rw [hfun]
      exact ContDiff.sum fun k0 _ => (ContinuousLinearMap.apply ℝ ℝ (basis3 k0)).contDiff.comp
        ((hpart_cd r0 k0).fderiv_right (m := ∞) (by simp))
    have hrew : laplacianVec η = (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ fun x r0 => laplacianVec η x r0 := by
      funext x; ext r0; rfl
    rw [hrew]; exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr hcomp)
  have hdiv_cd : ContDiff ℝ ∞ (divVec η) := ContDiff.sum fun k0 _ => hpart_cd k0 k0
  obtain ⟨Mlap, hMlap⟩ := (isCompact_closedBall (0 : Space3) R).exists_bound_of_continuousOn hlap_cd.continuous.continuousOn
  obtain ⟨Mdiv, hMdiv⟩ := (isCompact_closedBall (0 : Space3) R).exists_bound_of_continuousOn hdiv_cd.continuous.continuousOn
  choose Mpart hMpart using fun r0 k0 : Fin 3 =>
    (isCompact_closedBall (0 : Space3) R).exists_bound_of_continuousOn (hpart_cd r0 k0).continuous.continuousOn
  let M_η : ℝ := max (max Mlap 0) (max (max Mdiv 0) (∑ r0 : Fin 3, ∑ k0 : Fin 3, max (Mpart r0 k0) 0)) + 1
  have hMη_pos : 0 < M_η := by
    have : 0 ≤ max (max Mlap 0) (max (max Mdiv 0) (∑ r0 : Fin 3, ∑ k0 : Fin 3, max (Mpart r0 k0) 0)) :=
      le_trans (le_max_right Mlap 0) (le_max_left _ _)
    dsimp [M_η]; linarith
  let C_lin : ℝ := M_η * Real.sqrt V_R * (M * R ^ d)
  let C_nl : ℝ := 9 * M_η * (M * R ^ d) * (M * (R + 1) ^ d)
  let C_dr : ℝ := 36 * M_η * CV * Real.sqrt V_R * (M * R ^ d)
  let C_def : ℝ := 9 * M_η * Real.sqrt V_R * Real.sqrt CD
  let C_eq : ℝ := C_lin + C_nl + C_dr + C_def + M_η * Cp + 1
  refine ⟨C_eq, by dsimp [C_eq, C_lin, C_nl, C_dr, C_def]; positivity,
    fun b ε h t w0 w gradW p zH z_meas hε hεt ht1 hh hh_le hreg hE hzH_cont hz_asm hz_ae hzH_ae
      hg_mem hwg hprops s1 hs1 s2 hs2 => ?_⟩
  wlog h12 : s1 ≤ s2 generalizing s1 s2
  · have hlt : s2 ≤ s1 := (not_le.mp h12).le
    rw [abs_sub_comm, abs_sub_comm s2 s1]
    exact this s2 hs2 s1 hs1 hlt
  rcases hprops with ⟨hF_mem, hp_mem, hdist, hp_riesz⟩
  have ht_pos : 0 < t := lt_trans hε hεt
  have hr_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hσ_pos : 0 < ε / t := div_pos hε ht_pos
  have hσ_lt1 : ε / t < 1 := (div_lt_one ht_pos).mpr hεt
  have hδ_pos : 0 < h / Real.sqrt t := div_pos hh hr_pos
  have hδ_le1 : h / Real.sqrt t ≤ 1 := by rw [div_le_one hr_pos]; exact hh_le.trans (Real.sqrt_le_sqrt hεt.le)
  let r := Real.sqrt t
  let σ := ε / t
  let F_res : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y r0 k0 =>
    t ^ a * outerProd (z_meas s y) (mollify ker (h / r) (z_meas s) y) r0 k0
    + outerProd (z_meas s y) (r • multiApproxProfile c θ cfg b (t * s) (cfg.centers i + r • y)) r0 k0
    + outerProd (r • multiApproxProfile c θ cfg b (t * s) (cfg.centers i + r • y)) (z_meas s y) r0 k0
    + t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0
  let p_res : ℝ → Space3 → ℝ := fun s y => r ^ (2 - 2 * a) * p (t * s) (cfg.centers i + r • y)
  let f_pair : ℝ → ℝ := fun s => ∫ y : Space3, inner ℝ (z_meas s y) (η y)
  let g_rhs : ℝ → ℝ := fun s =>
    ∫ y : Space3, (inner ℝ (z_meas s y) (laplacianVec η y)
      + ∑ r0 : Fin 3, ∑ k0 : Fin 3, F_res s y r0 k0 * partialDerivScalar k0 (fun u => η u r0) y
      + p_res s y * divVec η y)
  -- Check continuity of `f_pair` on `[σ, 1]`, integrability of `g_rhs` on `(σ, 1)`, and weak derivative identity!
  have hf_cont : ContinuousOn f_pair (Set.Icc σ 1) := by
    have hη_mem : MemLp η 2 volume := hη.1.continuous.memLp_of_hasCompactSupport hη.2
    have h1 : ContinuousOn (fun s => inner ℝ (zH s).1 (hη_mem.toLp η)) (Set.Icc σ 1) :=
      (continuous_subtype_val.comp_continuousOn hzH_cont).inner continuousOn_const
    refine h1.congr fun s hs => ?_
    dsimp [f_pair]; rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hzH_ae s hs, hη_mem.coeFn_toLp] with y hy1 hy2; rw [hy1, hy2]
  have hpart_zero : ∀ r0 k0 : Fin 3, ∀ y ∉ Metric.ball (0 : Space3) R, partialDerivScalar k0 (fun z => η z r0) y = 0 := by
    intro r0 k0 y hy
    have hnot : y ∉ tsupport η := fun hm => hy (hη_ball hm)
    have heq : (fun z => η z r0) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
    unfold partialDerivScalar; rw [heq.fderiv_eq, fderiv_const_apply]; simp
  have hdiv_zero : ∀ y ∉ Metric.ball (0 : Space3) R, divVec η y = 0 := fun y hy =>
    Finset.sum_eq_zero fun k0 _ => hpart_zero k0 k0 y hy
  have hlap_zero : ∀ y ∉ Metric.ball (0 : Space3) R, laplacianVec η y = 0 := by
    intro y hy
    have hnot : y ∉ tsupport η := fun hm => hy (hη_ball hm)
    ext r0; change ∑ k0 : Fin 3, partialDerivScalar k0 (fun w => partialDerivScalar k0 (fun z => η z r0) w) y = 0
    refine Finset.sum_eq_zero fun k0 _ => ?_
    have hpk0 : (fun w => partialDerivScalar k0 (fun z => η z r0) w) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with w hw
      have heqw : (fun z => η z r0) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hw] with z hz
        simp [image_eq_zero_of_notMem_tsupport hz]
      unfold partialDerivScalar; rw [heqw.fderiv_eq, fderiv_const_apply]; simp
    unfold partialDerivScalar at hpk0 ⊢; rw [hpk0.fderiv_eq, fderiv_const_apply]; simp
  have hpart_mem : ∀ r0 k0 : Fin 3, MemLp (fun y => partialDerivScalar k0 (fun z => η z r0) y) 2 volume := fun r0 k0 =>
    (hpart_cd r0 k0).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) R) fun y hy => by
        by_contra hnot; exact hy (hpart_zero r0 k0 y fun hm => hnot (Metric.ball_subset_closedBall hm)))
  have hdiv_mem : MemLp (divVec η) 2 volume :=
    hdiv_cd.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) R) fun y hy => by
        by_contra hnot; exact hy (hdiv_zero y fun hm => hnot (Metric.ball_subset_closedBall hm)))
  have hlap_mem : MemLp (laplacianVec η) 2 volume :=
    hlap_cd.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) R) fun y hy => by
        by_contra hnot; exact hy (hlap_zero y fun hm => hnot (Metric.ball_subset_closedBall hm)))
  -- Integrability of `g_rhs` on `(σ, 1)` from `z_meas, F_res, p_res ∈ L²((σ, 1) × ℝ³)`!
  have : IsFiniteMeasure (volume.restrict (Set.Ioo σ 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hg_prod_int : Integrable (fun sy : ℝ × Space3 =>
      inner ℝ (z_meas sy.1 sy.2) (laplacianVec η sy.2)
      + ∑ r0 : Fin 3, ∑ k0 : Fin 3, F_res sy.1 sy.2 r0 k0 * partialDerivScalar k0 (fun u => η u r0) sy.2
      + p_res sy.1 sy.2 * divVec η sy.2)
      ((volume.restrict (Set.Ioo σ 1)).prod (volume : Measure Space3)) := by
    have hmul_prod : ∀ {A B : ℝ × Space3 → ℝ},
        MemLp A 2 ((volume.restrict (Set.Ioo σ 1)).prod volume) →
        MemLp B 2 ((volume.restrict (Set.Ioo σ 1)).prod volume) →
        Integrable (fun sy => A sy * B sy) ((volume.restrict (Set.Ioo σ 1)).prod volume) := by
      intro A B hA hB
      exact (hA.norm.integrable_sq.add hB.norm.integrable_sq).mono' (hA.aestronglyMeasurable.mul hB.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun sy => by
          change ‖A sy * B sy‖ ≤ ‖A sy‖ ^ 2 + ‖B sy‖ ^ 2
          simp only [Real.norm_eq_abs, abs_mul]; nlinarith [sq_nonneg (|A sy| - |B sy|)])
    have hmem_snd : ∀ {E : Type} [NormedAddCommGroup E] {ψ : Space3 → E},
        MemLp ψ 2 volume → MemLp (fun sy : ℝ × Space3 => ψ sy.2) 2 ((volume.restrict (Set.Ioo σ 1)).prod volume) := by
      intro E _ ψ hψ
      refine (memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable.comp_snd).mpr ?_
      have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioo σ 1)) :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))
      exact (h1.mul_prod hψ.norm.integrable_sq).congr (Filter.Eventually.of_forall fun sy => by simp)
    -- `z_meas ∈ L²((σ, 1) × ℝ³)` (bounded in `H` by `hzH_cont`)
    obtain ⟨Mz, hMz⟩ := isCompact_Icc.exists_bound_of_continuousOn hzH_cont
    let Mz' : ℝ := max Mz 0 + 1
    have hz_mem_prod : MemLp (fun sy : ℝ × Space3 => z_meas sy.1 sy.2) 2 ((volume.restrict (Set.Ioo σ 1)).prod volume) := by
      refine (memLp_two_iff_integrable_sq_norm hz_asm).mpr ((integrable_prod_iff (hz_asm.norm.pow 2)).mpr ⟨?_, ?_⟩)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact ((Lp.memLp (zH s).1).ae_eq (hzH_ae s ⟨hs.1.le, hs.2.le⟩)).norm.integrable_sq
      · refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := Mz' ^ 2)).mono'
          ((hz_asm.norm.pow 2).norm.integral_prod_right') ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        change ‖∫ y : Space3, ‖‖z_meas s y‖ ^ 2‖‖ ≤ Mz' ^ 2
        have hcongr : ∫ y : Space3, ‖‖z_meas s y‖ ^ 2‖ = ∫ y : Space3, ‖(zH s).1 y‖ ^ 2 :=
          integral_congr_ae (by filter_upwards [hzH_ae s ⟨hs.1.le, hs.2.le⟩] with y hy; rw [Real.norm_of_nonneg (sq_nonneg _), hy])
        rw [hcongr, LaneA.integral_norm_sq_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)]
        have hle : ‖(zH s).1‖ ≤ Mz' := by
          have h : ‖(zH s).1‖ ≤ Mz := hMz s ⟨hs.1.le, hs.2.le⟩; dsimp [Mz']; linarith [le_max_left Mz 0]
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have h1 : Integrable (fun sy : ℝ × Space3 => inner ℝ (z_meas sy.1 sy.2) (laplacianVec η sy.2))
        ((volume.restrict (Set.Ioo σ 1)).prod volume) :=
      (hz_mem_prod.norm.integrable_sq.add (hmem_snd hlap_mem).norm.integrable_sq).mono'
        (hz_asm.inner hlap_mem.aestronglyMeasurable.comp_snd)
        (Filter.Eventually.of_forall fun sy => by
          change ‖inner ℝ (z_meas sy.1 sy.2) (laplacianVec η sy.2)‖ ≤ ‖z_meas sy.1 sy.2‖ ^ 2 + ‖laplacianVec η sy.2‖ ^ 2
          rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖z_meas sy.1 sy.2‖ - ‖laplacianVec η sy.2‖)]))
    have h2 : Integrable (fun sy : ℝ × Space3 => ∑ r0 : Fin 3, ∑ k0 : Fin 3,
        F_res sy.1 sy.2 r0 k0 * partialDerivScalar k0 (fun u => η u r0) sy.2)
        ((volume.restrict (Set.Ioo σ 1)).prod volume) :=
      integrable_finsetSum _ fun r0 _ => integrable_finsetSum _ fun k0 _ =>
        hmul_prod (hF_mem r0 k0) (hmem_snd (hpart_mem r0 k0))
    have h3 : Integrable (fun sy : ℝ × Space3 => p_res sy.1 sy.2 * divVec η sy.2)
        ((volume.restrict (Set.Ioo σ 1)).prod volume) :=
      hmul_prod hp_mem (hmem_snd hdiv_mem)
    exact (h1.add h2).add h3
  have hg_int : IntegrableOn g_rhs (Set.Ioo σ 1) := hg_prod_int.integral_prod_left
  -- Weak derivative identity: test `hdist` with `ψ(s, y) = χ(s) • η(y)`!
  have hweak_f : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Set.Ioo σ 1 →
      ∫ s in Set.Ioo σ 1, (-f_pair s * deriv χ s - g_rhs s * χ s) = 0 := by
    intro χ hχ_cd hχ_supp hχ_sub
    let ψ : ℝ × Space3 → Space3 := fun sy => χ sy.1 • η sy.2
    have hψ_cd : ContDiff ℝ ∞ ψ := (hχ_cd.comp contDiff_fst).smul (hη.1.comp contDiff_snd)
    have hψ_supp : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact (hχ_supp.isCompact.prod hη.2.isCompact) fun sy hsy => by
        have h1 : χ sy.1 ≠ 0 := fun h0 => hsy (by simp [ψ, h0])
        have h2 : η sy.2 ≠ 0 := fun h0 => hsy (by simp [ψ, h0])
        exact ⟨subset_tsupport χ h1, subset_tsupport η h2⟩
    have hψ_sub : tsupport ψ ⊆ Set.Ioo σ 1 ×ˢ (Set.univ : Set Space3) := by
      have hsup : Function.support ψ ⊆ tsupport χ ×ˢ tsupport η := by
        intro sy hsy
        rw [Function.mem_support] at hsy
        exact ⟨subset_tsupport χ fun h0 => hsy (by simp [ψ, h0]), subset_tsupport η fun h0 => hsy (by simp [ψ, h0])⟩
      exact (closure_minimal hsup ((isClosed_tsupport χ).prod (isClosed_tsupport η))).trans
        (Set.prod_mono hχ_sub (Set.subset_univ _))
    have hd := hdist ψ hψ_cd hψ_supp hψ_sub
    rw [← hd]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_prod_int.prod_right_ae] with s hs hg_s_int
    have hdt : ∀ y : Space3, timeDerivVec ψ s y = deriv χ s • η y := fun y => by
      unfold timeDerivVec; exact ((hχ_cd.differentiable (by simp) s).hasDerivAt.smul_const (η y)).deriv
    have hlap : ∀ y : Space3, laplacianVec (fun u => ψ (s, u)) y = χ s • laplacianVec η y := fun y => by
      have h1 : (fun u : Space3 => ψ (s, u)) = fun u => χ s • η ((1 : ℝ) • (u - 0)) := by funext u; simp [ψ]
      rw [h1, laplacianVec_rescaled hη.1]; simp
    have hpart : ∀ r0 k0 y, partialDerivScalar k0 (fun u => ψ (s, u) r0) y = χ s * partialDerivScalar k0 (fun u => η u r0) y := by
      intro r0 k0 y
      have h1 : (fun u : Space3 => ψ (s, u) r0) = fun u => (χ s • η ((1 : ℝ) • (u - 0))) r0 := by funext u; simp [ψ]
      rw [h1, partialDerivScalar_rescaled hη.1]; simp
    have hdiv : ∀ y : Space3, divVec (fun u => ψ (s, u)) y = χ s * divVec η y := fun y => by
      have h1 : (fun u : Space3 => ψ (s, u)) = fun u => χ s • η ((1 : ℝ) • (u - 0)) := by funext u; simp [ψ]
      rw [h1, divVec_rescaled hη.1]; simp
    have hf_s_int : Integrable (fun y : Space3 => inner ℝ (z_meas s y) (η y)) volume := by
      have h1 := integrable_inner_smooth_compact (zH s).1 hη
      refine h1.congr ?_
      filter_upwards [hzH_ae s ⟨hs.1.le, hs.2.le⟩] with y hy; rw [hy]
    have hpt_eq : (fun y : Space3 =>
        -inner ℝ (z_meas s y) (timeDerivVec ψ s y + laplacianVec (fun u => ψ (s, u)) y)
        - ∑ r0 : Fin 3, ∑ k0 : Fin 3, F_res s y r0 k0 * partialDerivScalar k0 (fun u => ψ (s, u) r0) y
        - p_res s y * divVec (fun u => ψ (s, u)) y) =
        fun y => (-deriv χ s) * inner ℝ (z_meas s y) (η y) -
          χ s * (inner ℝ (z_meas s y) (laplacianVec η y)
            + ∑ r0 : Fin 3, ∑ k0 : Fin 3, F_res s y r0 k0 * partialDerivScalar k0 (fun u => η u r0) y
            + p_res s y * divVec η y) := by
      funext y
      rw [hdt, hlap, hdiv, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      simp_rw [hpart, ← mul_assoc, mul_comm _ (χ s), mul_assoc, ← Finset.mul_sum]
      ring
    rw [hpt_eq, integral_sub (hf_s_int.const_mul _) (hg_s_int.const_mul _),
      integral_const_mul, integral_const_mul]
    dsimp [f_pair, g_rhs]; ring
  -- Apply `sub_eq_setIntegral_of_weak_deriv_L1`!
  have hftc := sub_eq_setIntegral_of_weak_deriv_L1 hσ_lt1 hf_cont hg_int hweak_f s1 hs1 s2 hs2 h12
  rw [hftc, abs_of_nonneg (sub_nonneg.mpr h12)]
  -- Bound `|∫_{s1}^{s2} g_rhs s ds| ≤ ∫_{s1}^{s2} |g_rhs s| ds`!
  have hsub_Ioo : Set.Ioo s1 s2 ⊆ Set.Ioo σ 1 := Set.Ioo_subset_Ioo hs1.1 hs2.2
  have hres_ball := rescaled_ball_energy_le_of_supCenteredEnergy ha_pos hε hεt.le ht1 hM hreg.continuous_H
    hreg.grad_memLp2 (cfg.centers i) hE
  have hz_ball : ∀ s ∈ Set.Icc σ 1, ∀ ρ0 : ℝ, 1 ≤ ρ0 →
      ∫ y in Metric.ball (0 : Space3) ρ0, ‖z_meas s y‖ ^ 2 ≤ (M * ρ0 ^ d) ^ 2 := by
    intro s hs ρ0 hρ0
    have hts : t * s ∈ Set.Icc ε t := ⟨by have h1 := mul_le_mul_of_nonneg_left hs.1 ht_pos.le; rwa [mul_div_cancel₀ _ ht_pos.ne'] at h1,
      by nlinarith [hs.2]⟩
    have hcongr : ∫ y in Metric.ball (0 : Space3) ρ0, ‖z_meas s y‖ ^ 2 =
        ∫ y in Metric.ball (0 : Space3) ρ0, ‖t ^ ((1 : ℝ) / 2 - a) • (w (t * s)).1 (cfg.centers i + r • y)‖ ^ 2 := by
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hz_ae s hs] with y hy
      rw [hy]; congr 2; dsimp [r]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht_pos.le]; congr 1; ring
    rw [hcongr]; exact hres_ball.1 (t * s) hts ρ0 hρ0
  have hMlap_le : ∀ y ∈ Metric.ball (0 : Space3) R, ‖laplacianVec η y‖ ≤ M_η := fun y hy => by
    have h1 := hMlap y (Metric.ball_subset_closedBall hy)
    dsimp [M_η]; linarith [le_max_left Mlap 0, le_max_left (max Mlap 0) (max (max Mdiv 0) (∑ r0 : Fin 3, ∑ k0 : Fin 3, max (Mpart r0 k0) 0))]
  have hMdiv_le : ∀ y ∈ Metric.ball (0 : Space3) R, |divVec η y| ≤ M_η := fun y hy => by
    have h1 : |divVec η y| ≤ Mdiv := by simpa [Real.norm_eq_abs] using hMdiv y (Metric.ball_subset_closedBall hy)
    have h2 : Mdiv ≤ max Mdiv 0 := le_max_left _ _
    have h3 : max Mdiv 0 ≤ max (max Mdiv 0) (∑ r0 : Fin 3, ∑ k0 : Fin 3, max (Mpart r0 k0) 0) := le_max_left _ _
    have h4 := le_max_right (max Mlap 0) (max (max Mdiv 0) (∑ r0 : Fin 3, ∑ k0 : Fin 3, max (Mpart r0 k0) 0))
    dsimp [M_η]; linarith
  have hMpart_le : ∀ r0 k0 : Fin 3, ∀ y ∈ Metric.ball (0 : Space3) R, |partialDerivScalar k0 (fun z => η z r0) y| ≤ M_η := by
    intro r0 k0 y hy
    have h1 : |partialDerivScalar k0 (fun z => η z r0) y| ≤ max (Mpart r0 k0) 0 :=
      (show |partialDerivScalar k0 (fun z => η z r0) y| ≤ Mpart r0 k0 from
        by simpa [Real.norm_eq_abs] using hMpart r0 k0 y (Metric.ball_subset_closedBall hy)).trans (le_max_left _ _)
    have h2 : max (Mpart r0 k0) 0 ≤ ∑ r1 : Fin 3, ∑ k1 : Fin 3, max (Mpart r1 k1) 0 :=
      le_trans (Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ k0))
        (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _) (Finset.mem_univ r0))
    have h3 := le_max_right (max Mdiv 0) (∑ r1 : Fin 3, ∑ k1 : Fin 3, max (Mpart r1 k1) 0)
    have h4 := le_max_right (max Mlap 0) (max (max Mdiv 0) (∑ r1 : Fin 3, ∑ k1 : Fin 3, max (Mpart r1 k1) 0))
    dsimp [M_η]; linarith
  -- Bound `|g_rhs s|` for a.e. `s ∈ (s1, s2)`!
  have : IsFiniteMeasure (volume.restrict (Set.Ioo s1 s2)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hp_int_s12 : Integrable (fun sy : ℝ × Space3 => |p_res sy.1 sy.2|)
      ((volume.restrict (Set.Ioo s1 s2)).prod (volume.restrict (Metric.ball (0 : Space3) R))) := by
    have : IsFiniteMeasure ((volume.restrict (Set.Ioo s1 s2)).prod (volume.restrict (Metric.ball (0 : Space3) R))) :=
      inferInstance
    exact ((hp_mem.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_Ioo le_rfl) Measure.restrict_le_self)).integrable one_le_two).norm
  have hg_slice_le : ∀ᵐ s ∂(volume.restrict (Set.Ioo s1 s2)),
      |g_rhs s| ≤ (C_lin + C_nl + C_def) + (C_dr / 2) * (Real.sqrt s)⁻¹ +
        M_η * ∫ y in Metric.ball (0 : Space3) R, |p_res s y| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hsub_Ioo hg_prod_int.prod_right_ae,
      hp_int_s12.prod_right_ae] with s hs hg_s hp_s_ball
    have hs_big : s ∈ Set.Ioo σ 1 := hsub_Ioo hs
    have hs_pos : 0 < s := lt_trans hσ_pos hs_big.1
    have hts_pos : 0 < t * s := mul_pos ht_pos hs_pos
    have hts_le1 : t * s ≤ 1 := by nlinarith [hs_big.2, ht1]
    have hz_s : MemLp (z_meas s) 2 volume := (Lp.memLp (zH s).1).ae_eq (hzH_ae s ⟨hs_big.1.le, hs_big.2.le⟩)
    have hm_s : MemLp (mollify ker (h / r) (z_meas s)) 2 volume := (integral_mollify_sq_le ker hδ_pos hz_s).1
    have hzero_g : ∀ y ∉ Metric.ball (0 : Space3) R,
        (inner ℝ (z_meas s y) (laplacianVec η y)
          + ∑ r0 : Fin 3, ∑ k0 : Fin 3, F_res s y r0 k0 * partialDerivScalar k0 (fun u => η u r0) y
          + p_res s y * divVec η y) = 0 := fun y hy => by
      simp [hlap_zero y hy, hpart_zero _ _ y hy, hdiv_zero y hy]
    dsimp [g_rhs]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_g]
    have hpt_bound : ∀ y ∈ Metric.ball (0 : Space3) R,
        |inner ℝ (z_meas s y) (laplacianVec η y)
          + ∑ r0 : Fin 3, ∑ k0 : Fin 3, F_res s y r0 k0 * partialDerivScalar k0 (fun u => η u r0) y
          + p_res s y * divVec η y| ≤
        M_η * ‖z_meas s y‖
        + 9 * M_η * (‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖)
        + 18 * M_η * (CV / Real.sqrt s) * ‖z_meas s y‖
        + M_η * (∑ r0 : Fin 3, ∑ k0 : Fin 3, |t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0|)
        + M_η * |p_res s y| := by
      intro y hy
      have hV_y : ‖r • multiApproxProfile c θ cfg b (t * s) (cfg.centers i + r • y)‖ ≤ CV / Real.sqrt s := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
        have h1 := (hCV_bd b (t * s) hts_pos hts_le1).2 (cfg.centers i + r • y)
        rw [Real.sqrt_mul ht_pos.le s] at h1
        calc r * ‖multiApproxProfile c θ cfg b (t * s) (cfg.centers i + r • y)‖
            ≤ r * (CV / (r * Real.sqrt s)) := mul_le_mul_of_nonneg_left h1 hr_pos.le
          _ = (r * r⁻¹) * (CV * (Real.sqrt s)⁻¹) := by rw [div_eq_mul_inv, mul_inv]; ring
          _ = CV / Real.sqrt s := by rw [mul_inv_cancel₀ hr_pos.ne', one_mul, div_eq_mul_inv]
      have h1 : |inner ℝ (z_meas s y) (laplacianVec η y)| ≤ M_η * ‖z_meas s y‖ :=
        (abs_real_inner_le_norm _ _).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hMlap_le y hy) (norm_nonneg _))
      have h3 : |p_res s y * divVec η y| ≤ M_η * |p_res s y| := by
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hMdiv_le y hy) (abs_nonneg _)
      have h2_term : ∀ r0 k0 : Fin 3, |F_res s y r0 k0 * partialDerivScalar k0 (fun u => η u r0) y| ≤
          M_η * (‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖)
          + 2 * M_η * (CV / Real.sqrt s) * ‖z_meas s y‖
          + M_η * |t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0| := by
        intro r0 k0
        rw [abs_mul]
        have hta : t ^ a ≤ 1 := Real.rpow_le_one ht_pos.le ht1 ha_pos.le
        have hF_abs : |F_res s y r0 k0| ≤ ‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖
            + 2 * (CV / Real.sqrt s) * ‖z_meas s y‖
            + |t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0| := by
          dsimp [F_res]
          have ha_nl : |t ^ a * outerProd (z_meas s y) (mollify ker (h / r) (z_meas s) y) r0 k0| ≤
              ‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖ := by
            rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos a), outerProd, abs_mul]
            have h1' : |z_meas s y r0| ≤ ‖z_meas s y‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z_meas s y) r0
            have h2' : |mollify ker (h / r) (z_meas s) y k0| ≤ ‖mollify ker (h / r) (z_meas s) y‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (mollify ker (h / r) (z_meas s) y) k0
            have h12' := mul_le_mul h1' h2' (abs_nonneg _) (norm_nonneg _)
            calc t ^ a * (|z_meas s y r0| * |mollify ker (h / r) (z_meas s) y k0|)
                ≤ 1 * (‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖) :=
                  mul_le_mul hta h12' (by positivity) zero_le_one
              _ = ‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖ := one_mul _
          have ha_d1 : |outerProd (z_meas s y) (r • multiApproxProfile c θ cfg b (t * s) (cfg.centers i + r • y)) r0 k0| ≤
              (CV / Real.sqrt s) * ‖z_meas s y‖ := by
            unfold outerProd; rw [abs_mul, mul_comm]
            have hb1 : |(r • multiApproxProfile c θ cfg b (t * s) (cfg.centers i + r • y)) k0| ≤ CV / Real.sqrt s :=
              le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (r • multiApproxProfile c θ cfg b (t * s) (cfg.centers i + r • y)) k0) hV_y
            have hb2 : |z_meas s y r0| ≤ ‖z_meas s y‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z_meas s y) r0
            exact mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)
          have ha_d2 : |outerProd (r • multiApproxProfile c θ cfg b (t * s) (cfg.centers i + r • y)) (z_meas s y) r0 k0| ≤
              (CV / Real.sqrt s) * ‖z_meas s y‖ := by
            unfold outerProd; rw [abs_mul]
            have hb1 : |(r • multiApproxProfile c θ cfg b (t * s) (cfg.centers i + r • y)) r0| ≤ CV / Real.sqrt s :=
              le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (r • multiApproxProfile c θ cfg b (t * s) (cfg.centers i + r • y)) r0) hV_y
            have hb2 : |z_meas s y k0| ≤ ‖z_meas s y‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z_meas s y) k0
            exact mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)
          linarith [abs_add_le (t ^ a * outerProd (z_meas s y) (mollify ker (h / r) (z_meas s) y) r0 k0 +
              outerProd (z_meas s y) (r • multiApproxProfile c θ cfg b (t * s) (cfg.centers i + r • y)) r0 k0 +
              outerProd (r • multiApproxProfile c θ cfg b (t * s) (cfg.centers i + r • y)) (z_meas s y) r0 k0)
              (t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0),
            abs_add_le (t ^ a * outerProd (z_meas s y) (mollify ker (h / r) (z_meas s) y) r0 k0 +
              outerProd (z_meas s y) (r • multiApproxProfile c θ cfg b (t * s) (cfg.centers i + r • y)) r0 k0)
              (outerProd (r • multiApproxProfile c θ cfg b (t * s) (cfg.centers i + r • y)) (z_meas s y) r0 k0),
            abs_add_le (t ^ a * outerProd (z_meas s y) (mollify ker (h / r) (z_meas s) y) r0 k0)
              (outerProd (z_meas s y) (r • multiApproxProfile c θ cfg b (t * s) (cfg.centers i + r • y)) r0 k0)]
        have hmul := mul_le_mul hF_abs (hMpart_le r0 k0 y hy) (abs_nonneg _) (by positivity)
        linarith
      have h2_sum : |∑ r0 : Fin 3, ∑ k0 : Fin 3, F_res s y r0 k0 * partialDerivScalar k0 (fun u => η u r0) y| ≤
          9 * M_η * (‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖)
          + 18 * M_η * (CV / Real.sqrt s) * ‖z_meas s y‖
          + M_η * ∑ r0 : Fin 3, ∑ k0 : Fin 3, |t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0| := by
        calc |∑ r0 : Fin 3, ∑ k0 : Fin 3, F_res s y r0 k0 * partialDerivScalar k0 (fun u => η u r0) y|
            ≤ ∑ r0 : Fin 3, ∑ k0 : Fin 3, |F_res s y r0 k0 * partialDerivScalar k0 (fun u => η u r0) y| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r0 _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ r0 : Fin 3, ∑ k0 : Fin 3, (M_η * (‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖)
                + 2 * M_η * (CV / Real.sqrt s) * ‖z_meas s y‖
                + M_η * |t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0|) :=
              Finset.sum_le_sum fun r0 _ => Finset.sum_le_sum fun k0 _ => h2_term r0 k0
          _ = 9 * M_η * (‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖)
              + 18 * M_η * (CV / Real.sqrt s) * ‖z_meas s y‖
              + M_η * ∑ r0 : Fin 3, ∑ k0 : Fin 3, |t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0| := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
      linarith [abs_add_le (inner ℝ (z_meas s y) (laplacianVec η y) +
          ∑ r0 : Fin 3, ∑ k0 : Fin 3, F_res s y r0 k0 * partialDerivScalar k0 (fun u => η u r0) y) (p_res s y * divVec η y),
        abs_add_le (inner ℝ (z_meas s y) (laplacianVec η y))
          (∑ r0 : Fin 3, ∑ k0 : Fin 3, F_res s y r0 k0 * partialDerivScalar k0 (fun u => η u r0) y)]
    -- Integrate `hpt_bound` over `B_R`!
    have hz_L1_int : IntegrableOn (fun y => ‖z_meas s y‖) (Metric.ball (0 : Space3) R) :=
      (hz_s.norm.restrict (s := Metric.ball (0 : Space3) R)).integrable one_le_two
    have hzm_int : IntegrableOn (fun y => ‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖) (Metric.ball (0 : Space3) R) :=
      (integrable_mul_of_memLp_two hz_s.norm hm_s.norm).integrableOn
    have hD_int_ball : IntegrableOn (fun y => ∑ r0 : Fin 3, ∑ k0 : Fin 3,
        |t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0|) (Metric.ball (0 : Space3) R) :=
      integrable_finsetSum _ fun r0 _ => integrable_finsetSum _ fun k0 _ =>
        (((continuous_multiDefectTensor_slice c θ cfg b hts_pos hts_le1 (cfg.centers i) r r0 k0).const_mul (t ^ (1 - a))).abs.continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : Space3) R)).mono_set Metric.ball_subset_closedBall
    have hdom_y : IntegrableOn (fun y : Space3 =>
        M_η * ‖z_meas s y‖ + 9 * M_η * (‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖)
        + 18 * M_η * (CV / Real.sqrt s) * ‖z_meas s y‖
        + M_η * (∑ r0 : Fin 3, ∑ k0 : Fin 3, |t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0|)
        + M_η * |p_res s y|) (Metric.ball (0 : Space3) R) :=
      ((((hz_L1_int.const_mul _).add (hzm_int.const_mul _)).add (hz_L1_int.const_mul _)).add
        (hD_int_ball.const_mul _)).add (hp_s_ball.const_mul _)
    have hstep := abs_integral_le_integral_abs.trans
      (setIntegral_mono_on hg_s.integrableOn.abs hdom_y measurableSet_ball hpt_bound)
    have h1i : IntegrableOn (fun y => M_η * ‖z_meas s y‖) (Metric.ball (0 : Space3) R) := hz_L1_int.const_mul _
    have h2i : IntegrableOn (fun y => 9 * M_η * (‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖)) (Metric.ball (0 : Space3) R) := hzm_int.const_mul _
    have h3i : IntegrableOn (fun y => 18 * M_η * (CV / Real.sqrt s) * ‖z_meas s y‖) (Metric.ball (0 : Space3) R) := hz_L1_int.const_mul _
    have h4i : IntegrableOn (fun y => M_η * ∑ r0 : Fin 3, ∑ k0 : Fin 3, |t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0|) (Metric.ball (0 : Space3) R) := hD_int_ball.const_mul _
    have h5i : IntegrableOn (fun y => M_η * |p_res s y|) (Metric.ball (0 : Space3) R) := hp_s_ball.const_mul _
    have h12i : IntegrableOn (fun y => M_η * ‖z_meas s y‖ + 9 * M_η * (‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖)) (Metric.ball (0 : Space3) R) := h1i.add h2i
    have h123i : IntegrableOn (fun y => M_η * ‖z_meas s y‖ + 9 * M_η * (‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖) + 18 * M_η * (CV / Real.sqrt s) * ‖z_meas s y‖) (Metric.ball (0 : Space3) R) := h12i.add h3i
    have h1234i : IntegrableOn (fun y => M_η * ‖z_meas s y‖ + 9 * M_η * (‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖) + 18 * M_η * (CV / Real.sqrt s) * ‖z_meas s y‖ + M_η * ∑ r0 : Fin 3, ∑ k0 : Fin 3, |t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0|) (Metric.ball (0 : Space3) R) := h123i.add h4i
    rw [integral_add h1234i h5i, integral_add h123i h4i, integral_add h12i h3i, integral_add h1i h2i,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hstep
    have hz_L1_le : ∫ y in Metric.ball (0 : Space3) R, ‖z_meas s y‖ ≤ (M * R ^ d) * Real.sqrt V_R := by
      have hcs := setIntegral_ball_mul_le_sqrt (R := R) (hz_s.norm.restrict (s := Metric.ball (0 : Space3) R)) (memLp_const (1 : ℝ))
      simp only [abs_of_nonneg (norm_nonneg _), abs_one, mul_one, one_pow, setIntegral_const, smul_eq_mul, Measure.real] at hcs
      have hnz : Real.sqrt (∫ y in Metric.ball (0 : Space3) R, ‖z_meas s y‖ ^ 2) ≤ M * R ^ d := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ M * R ^ d)]
        exact Real.sqrt_le_sqrt (hz_ball s ⟨hs_big.1.le, hs_big.2.le⟩ R hR_ge1)
      exact hcs.trans (mul_le_mul_of_nonneg_right hnz (Real.sqrt_nonneg _))
    have hzm_le : ∫ y in Metric.ball (0 : Space3) R, ‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖ ≤
        (M * R ^ d) * (M * (R + 1) ^ d) := by
      have hcs := setIntegral_ball_mul_le_sqrt (R := R) (hz_s.norm.restrict (s := Metric.ball (0 : Space3) R))
        (hm_s.norm.restrict (s := Metric.ball (0 : Space3) R))
      simp_rw [abs_of_nonneg (norm_nonneg _)] at hcs
      have hnz : Real.sqrt (∫ y in Metric.ball (0 : Space3) R, ‖z_meas s y‖ ^ 2) ≤ M * R ^ d := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ M * R ^ d)]
        exact Real.sqrt_le_sqrt (hz_ball s ⟨hs_big.1.le, hs_big.2.le⟩ R hR_ge1)
      have hnm : Real.sqrt (∫ y in Metric.ball (0 : Space3) R, ‖mollify ker (h / r) (z_meas s) y‖ ^ 2) ≤ M * (R + 1) ^ d := by
        have hm1 := integral_ball_mollify_sq_le ker hδ_pos hR_pos 0 hz_s
        have hm2 : ∫ y in Metric.ball (0 : Space3) (R + h / r), ‖z_meas s y‖ ^ 2 ≤
            ∫ y in Metric.ball (0 : Space3) (R + 1), ‖z_meas s y‖ ^ 2 :=
          setIntegral_mono_set (hz_s.norm.integrable_sq).integrableOn
            (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall (Metric.ball_subset_ball (by linarith)))
        have hm3 := hz_ball s ⟨hs_big.1.le, hs_big.2.le⟩ (R + 1) (by linarith)
        rw [← Real.sqrt_sq (by positivity : 0 ≤ M * (R + 1) ^ d)]
        exact Real.sqrt_le_sqrt ((hm1.trans hm2).trans hm3)
      exact hcs.trans (mul_le_mul hnz hnm (Real.sqrt_nonneg _) (by positivity))
    have hD_le : ∫ y in Metric.ball (0 : Space3) R, ∑ r0 : Fin 3, ∑ k0 : Fin 3,
        |t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0| ≤ 9 * Real.sqrt V_R * Real.sqrt CD := by
      rw [integral_finsetSum _ fun r0 _ => integrable_finsetSum _ fun k0 _ =>
        (((continuous_multiDefectTensor_slice c θ cfg b hts_pos hts_le1 (cfg.centers i) r r0 k0).const_mul (t ^ (1 - a))).abs.continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : Space3) R)).mono_set Metric.ball_subset_closedBall]
      have hterm_D : ∀ r0 k0 : Fin 3, ∫ y in Metric.ball (0 : Space3) R,
          |t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0| ≤ Real.sqrt V_R * Real.sqrt CD := by
        intro r0 k0
        have hDc : Continuous (fun y : Space3 => t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0) :=
          (continuous_multiDefectTensor_slice c θ cfg b hts_pos hts_le1 (cfg.centers i) r r0 k0).const_mul (t ^ (1 - a))
        have hDm : MemLp (fun y : Space3 => t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0) 2
            (volume.restrict (Metric.ball (0 : Space3) R)) := by
          obtain ⟨MD, hMD⟩ := (isCompact_closedBall (0 : Space3) R).exists_bound_of_continuousOn hDc.continuousOn
          exact (memLp_const (max MD 0)).mono' hDc.aestronglyMeasurable.restrict
            (by filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
                exact (hMD y (Metric.ball_subset_closedBall hy)).trans (le_max_left _ _))
        have hcs := setIntegral_ball_mul_le_sqrt (R := R) hDm (memLp_const (1 : ℝ))
        simp only [abs_one, mul_one, one_pow, setIntegral_const, smul_eq_mul, Measure.real] at hcs
        have hDsq : ∫ y in Metric.ball (0 : Space3) R, (t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0) ^ 2 ≤ CD := by
          rcases hCD_bd b (t * s) hts_pos hts_le1 with ⟨hD_m, hD_int⟩
          have hsq_int : Integrable (fun y : Space3 => (t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0) ^ 2) volume := by
            have h0 : Integrable (fun x : Space3 => (multiDefectTensor c θ cfg b (t * s) x r0 k0) ^ 2) volume :=
              ((hD_m r0 k0).norm.integrable_sq).congr (Filter.Eventually.of_forall fun x => by dsimp only; rw [Real.norm_eq_abs, sq_abs])
            exact ((h0.comp_add_left (cfg.centers i)).comp_smul hr_pos.ne').const_mul ((t ^ (1 - a)) ^ 2) |>.congr
              (Filter.Eventually.of_forall fun y => by dsimp only; ring)
          have h1 := setIntegral_le_integral (s := Metric.ball (0 : Space3) R) hsq_int
            (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          have hrew : (fun y : Space3 => (t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0) ^ 2) =
              fun y => (t ^ (1 - a)) ^ 2 * (multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0) ^ 2 := by funext y; ring
          conv_rhs at h1 =>
            rw [hrew, integral_const_mul,
              integral_comp_add_smul_space3 (cfg.centers i) hr_pos (fun x => (multiDefectTensor c θ cfg b (t * s) x r0 k0) ^ 2),
              smul_eq_mul, ← mul_assoc]
          have hcoeff : (t ^ (1 - a)) ^ 2 * r ^ (-(3 : ℝ)) ≤ 1 := by
            have heq : (t ^ (1 - a)) ^ 2 * r ^ (-(3 : ℝ)) = t ^ ((1 : ℝ) / 2 - 2 * a) := by
              dsimp [r]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht_pos.le, Real.sqrt_eq_rpow,
                ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos]; congr 1; ring
            rw [heq]; exact Real.rpow_le_one ht_pos.le ht1 (by linarith)
          have hcomp_le : ∫ x : Space3, (multiDefectTensor c θ cfg b (t * s) x r0 k0) ^ 2 ≤ CD := by
            refine (integral_mono (((hD_m r0 k0).norm.integrable_sq).congr (Filter.Eventually.of_forall fun x => by
              dsimp only; rw [Real.norm_eq_abs, sq_abs]))
              (integrable_finsetSum _ fun p0 _ => integrable_finsetSum _ fun q0 _ =>
                ((hD_m p0 q0).norm.integrable_sq).congr (Filter.Eventually.of_forall fun x => by
                  dsimp only; rw [Real.norm_eq_abs, sq_abs])) fun x => ?_).trans hD_int
            dsimp only
            exact le_trans (Finset.single_le_sum (fun q0 _ => sq_nonneg _) (Finset.mem_univ k0))
              (Finset.single_le_sum (fun p0 _ => Finset.sum_nonneg fun q0 _ => sq_nonneg _) (Finset.mem_univ r0))
          have hnn : 0 ≤ ∫ x : Space3, (multiDefectTensor c θ cfg b (t * s) x r0 k0) ^ 2 := integral_nonneg fun _ => sq_nonneg _
          nlinarith
        calc ∫ y in Metric.ball (0 : Space3) R, |t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0|
            ≤ Real.sqrt (∫ y in Metric.ball (0 : Space3) R, (t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0) ^ 2) * Real.sqrt V_R := hcs
          _ ≤ Real.sqrt CD * Real.sqrt V_R := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hDsq) (Real.sqrt_nonneg _)
          _ = Real.sqrt V_R * Real.sqrt CD := mul_comm _ _
      calc ∑ r0 : Fin 3, ∫ y in Metric.ball (0 : Space3) R, ∑ k0 : Fin 3,
              |t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0|
          = ∑ r0 : Fin 3, ∑ k0 : Fin 3, ∫ y in Metric.ball (0 : Space3) R,
              |t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0| := by
            refine Finset.sum_congr rfl fun r0 _ => integral_finsetSum _ fun k0 _ =>
              (((continuous_multiDefectTensor_slice c θ cfg b hts_pos hts_le1 (cfg.centers i) r r0 k0).const_mul (t ^ (1 - a))).abs.continuousOn.integrableOn_compact
                (isCompact_closedBall (0 : Space3) R)).mono_set Metric.ball_subset_closedBall
        _ ≤ ∑ _r0 : Fin 3, ∑ _k0 : Fin 3, (Real.sqrt V_R * Real.sqrt CD) :=
            Finset.sum_le_sum fun r0 _ => Finset.sum_le_sum fun k0 _ => hterm_D r0 k0
        _ = 9 * Real.sqrt V_R * Real.sqrt CD := by norm_num; ring
    have h4mul1 : M_η * ∫ y in Metric.ball (0 : Space3) R, ‖z_meas s y‖ ≤ C_lin := by
      calc M_η * ∫ y in Metric.ball (0 : Space3) R, ‖z_meas s y‖
          ≤ M_η * ((M * R ^ d) * Real.sqrt V_R) := mul_le_mul_of_nonneg_left hz_L1_le hMη_pos.le
        _ = C_lin := by dsimp [C_lin]; ring
    have h4mul2 : 9 * M_η * ∫ y in Metric.ball (0 : Space3) R, ‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖ ≤ C_nl := by
      calc 9 * M_η * ∫ y in Metric.ball (0 : Space3) R, ‖z_meas s y‖ * ‖mollify ker (h / r) (z_meas s) y‖
          ≤ 9 * M_η * ((M * R ^ d) * (M * (R + 1) ^ d)) := mul_le_mul_of_nonneg_left hzm_le (by positivity)
        _ = C_nl := by dsimp [C_nl]; ring
    have h4mul3 : 18 * M_η * (CV / Real.sqrt s) * ∫ y in Metric.ball (0 : Space3) R, ‖z_meas s y‖ ≤ (C_dr / 2) * (Real.sqrt s)⁻¹ := by
      calc 18 * M_η * (CV / Real.sqrt s) * ∫ y in Metric.ball (0 : Space3) R, ‖z_meas s y‖
          ≤ 18 * M_η * (CV / Real.sqrt s) * ((M * R ^ d) * Real.sqrt V_R) := mul_le_mul_of_nonneg_left hz_L1_le (by positivity)
        _ = (C_dr / 2) * (Real.sqrt s)⁻¹ := by dsimp [C_dr]; rw [div_eq_mul_inv]; ring
    have h4mul4 : M_η * ∫ y in Metric.ball (0 : Space3) R, ∑ r0 : Fin 3, ∑ k0 : Fin 3,
        |t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0| ≤ C_def := by
      calc M_η * ∫ y in Metric.ball (0 : Space3) R, ∑ r0 : Fin 3, ∑ k0 : Fin 3,
              |t ^ (1 - a) * multiDefectTensor c θ cfg b (t * s) (cfg.centers i + r • y) r0 k0|
          ≤ M_η * (9 * Real.sqrt V_R * Real.sqrt CD) := mul_le_mul_of_nonneg_left hD_le hMη_pos.le
        _ = C_def := by dsimp [C_def]; ring
    linarith
  have hinv_sq := setIntegral_inv_sqrt_le (le_trans hσ_pos.le hs1.1) h12
  have hr1 : IntegrableOn (fun _ : ℝ => C_lin + C_nl + C_def) (Set.Ioo s1 s2) := integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hr2 : IntegrableOn (fun s : ℝ => (C_dr / 2) * (Real.sqrt s)⁻¹) (Set.Ioo s1 s2) := hinv_sq.1.const_mul _
  have hr3 : IntegrableOn (fun s : ℝ => M_η * ∫ y in Metric.ball (0 : Space3) R, |p_res s y|) (Set.Ioo s1 s2) :=
    hp_int_s12.integral_prod_left.const_mul M_η
  have htot : |∫ s in Set.Ioo s1 s2, g_rhs s| ≤
      ∫ s in Set.Ioo s1 s2, ((C_lin + C_nl + C_def) + (C_dr / 2) * (Real.sqrt s)⁻¹ +
        M_η * ∫ y in Metric.ball (0 : Space3) R, |p_res s y|) :=
    abs_integral_le_integral_abs.trans
      (integral_mono_ae (hg_int.mono_set hsub_Ioo).abs ((hr1.add hr2).add hr3) hg_slice_le)
  have h12_r : IntegrableOn (fun s : ℝ => (C_lin + C_nl + C_def) + (C_dr / 2) * (Real.sqrt s)⁻¹) (Set.Ioo s1 s2) := hr1.add hr2
  rw [integral_add h12_r hr3, integral_add hr1 hr2, setIntegral_const, smul_eq_mul, Measure.real,
    Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr h12), integral_const_mul, integral_const_mul] at htot
  have hp_bd := hCp_bd b ε h t w0 w gradW p zH z_meas hε hεt ht1 hh hh_le hreg hE hz_asm hz_ae hzH_ae
    hg_mem hwg hp_riesz hp_mem s1 hs1 s2 hs2 h12
  have hCdr_nn : 0 ≤ C_dr / 2 := by dsimp [C_dr]; positivity
  have hsub_nn : 0 ≤ s2 - s1 := sub_nonneg.mpr h12
  have hsq_nn : 0 ≤ Real.sqrt (s2 - s1) := Real.sqrt_nonneg _
  have hrp_nn : 0 ≤ (s2 - s1) ^ ((2 : ℝ) / 5) := Real.rpow_nonneg hsub_nn _
  have hClin_nn : 0 ≤ C_lin := by dsimp [C_lin]; positivity
  have hCnl_nn : 0 ≤ C_nl := by dsimp [C_nl]; positivity
  have hCdef_nn : 0 ≤ C_def := by dsimp [C_def]; positivity
  dsimp [C_eq]
  nlinarith [mul_le_mul_of_nonneg_left hinv_sq.2 hCdr_nn, mul_le_mul_of_nonneg_left hp_bd hMη_pos.le]

end Section4PartB

end NavierStokesPrevalence
