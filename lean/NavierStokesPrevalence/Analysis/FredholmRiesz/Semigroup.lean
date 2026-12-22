-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.FredholmRiesz

open Filter Topology Metric

/-! # Finite-dimensional strongly continuous semigroups and shifted exponential decay -/

section FiniteDimSemigroup

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- On a finite-dimensional real normed space `F`, a strongly continuous operator family on `[0, ∞)`
is continuous in operator norm on `[0, ∞)`. -/
theorem continuousOn_clm_of_strong {U : ℝ → F →L[ℝ] F}
    (hcont : ∀ f : F, ContinuousOn (fun τ : ℝ => U τ f) (Set.Ici 0)) :
    ContinuousOn U (Set.Ici 0) := by
  classical
  let m : ℕ := Module.finrank ℝ F
  let b : Module.Basis (Fin m) ℝ F := Module.finBasis ℝ F
  let φ : Fin m → (F →L[ℝ] ℝ) := fun i => (b.coord i).toContinuousLinearMap
  have hrep : ∀ τ : ℝ, U τ =
      ∑ i : Fin m, ContinuousLinearMap.smulRightL ℝ F F (φ i) (U τ (b i)) := by
    intro τ
    apply ContinuousLinearMap.ext
    intro f
    rw [FunLike.coe_sum, Finset.sum_apply]
    have hterm : ∀ i : Fin m,
        ContinuousLinearMap.smulRightL ℝ F F (φ i) (U τ (b i)) f =
          U τ ((b.repr f i) • b i) := by
      intro i
      change (φ i f) • U τ (b i) = U τ ((b.repr f i) • b i)
      rw [(U τ).map_smul]
      rfl
    simp_rw [hterm, ← map_sum, b.sum_repr f]
  have hsum_cont : ContinuousOn
      (fun τ : ℝ => ∑ i : Fin m, ContinuousLinearMap.smulRightL ℝ F F (φ i) (U τ (b i)))
      (Set.Ici 0) :=
    continuousOn_finsetSum Finset.univ fun i _ =>
      (ContinuousLinearMap.smulRightL ℝ F F (φ i)).continuous.comp_continuousOn (hcont (b i))
  exact hsum_cont.congr fun τ _ => hrep τ

/-- Every strongly continuous semigroup `U` on `[0, ∞)` on a finite-dimensional real normed space
`F` has an infinitesimal generator `L : F →L[ℝ] F` such that `U τ = NormedSpace.exp (τ • L)` for
all `τ ≥ 0`. -/
theorem exists_generator_of_semigroup {U : ℝ → F →L[ℝ] F}
    (hU0 : U 0 = 1)
    (hsemi : ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → U (τ₁ + τ₂) = U τ₁ * U τ₂)
    (hcont : ∀ f : F, ContinuousOn (fun τ : ℝ => U τ f) (Set.Ici 0)) :
    ∃ L : F →L[ℝ] F, ∀ τ : ℝ, 0 ≤ τ → U τ = NormedSpace.exp (τ • L) := by
  let +nondep : NormedAlgebra ℚ (F →L[ℝ] F) := .restrictScalars ℚ ℝ (F →L[ℝ] F)
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
  have hU_cont : ContinuousOn U (Set.Ici 0) := continuousOn_clm_of_strong hcont
  have h0_at : ContinuousWithinAt U (Set.Ici 0) 0 := hU_cont 0 h0_mem
  rcases Metric.continuousWithinAt_iff.mp h0_at (1 / 2 : ℝ) (by norm_num) with ⟨η, hη_pos, hη⟩
  let δ : ℝ := η / 2
  have hδ_pos : 0 < δ := half_pos hη_pos
  have hδ_bound : ∀ r ∈ Set.Icc (0 : ℝ) δ, ‖(1 : F →L[ℝ] F) - U r‖ ≤ (1 : ℝ) / 2 := by
    intro r hr
    have hdist : dist r 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      dsimp only [δ] at hr
      linarith [hr.2]
    have hUr := hη hr.1 hdist
    rw [hU0, dist_eq_norm, norm_sub_rev] at hUr
    exact hUr.le
  let J : F →L[ℝ] F := ∫ r in (0 : ℝ)..δ, U r
  have hU_int' : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable U MeasureTheory.volume a b := by
    intro a b ha hb
    refine (hU_cont.mono ?_).intervalIntegrable
    intro x hx
    rcases Set.mem_uIcc.mp hx with h1 | h1
    · exact le_trans ha h1.1
    · exact le_trans hb h1.1
  have hJ_unit : IsUnit J := by
    have h1_int : ∫ _r in (0 : ℝ)..δ, (1 : F →L[ℝ] F) = δ • (1 : F →L[ℝ] F) := by
      simp
    have hdiff_eq : (1 : F →L[ℝ] F) - δ⁻¹ • J =
        δ⁻¹ • ∫ r in (0 : ℝ)..δ, ((1 : F →L[ℝ] F) - U r) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hU_int' 0 δ le_rfl hδ_pos.le),
        h1_int, smul_sub, inv_smul_smul₀ hδ_pos.ne']
    have hnorm_lt : ‖(1 : F →L[ℝ] F) - δ⁻¹ • J‖ < 1 := by
      rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ_pos]
      have hint_le : ‖∫ r in (0 : ℝ)..δ, ((1 : F →L[ℝ] F) - U r)‖ ≤
          ((1 : ℝ) / 2) * |δ - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
        rw [Set.uIoc_of_le hδ_pos.le] at hr
        exact hδ_bound r ⟨hr.1.le, hr.2⟩
      rw [sub_zero, abs_of_pos hδ_pos] at hint_le
      calc δ⁻¹ * ‖∫ r in (0 : ℝ)..δ, ((1 : F →L[ℝ] F) - U r)‖
          ≤ δ⁻¹ * ((1 : ℝ) / 2 * δ) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hδ_pos.le)
        _ = (1 : ℝ) / 2 := by field_simp
        _ < 1 := by norm_num
    have hu1 : IsUnit (δ⁻¹ • J) := by
      have := isUnit_one_sub_of_norm_lt_one hnorm_lt
      simpa using this
    have hJ_eq : J = algebraMap ℝ (F →L[ℝ] F) δ * (δ⁻¹ • J) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_inv_smul₀ hδ_pos.ne']
    rw [hJ_eq]
    exact ((algebraMap ℝ (F →L[ℝ] F)).isUnit_map hδ_pos.ne'.isUnit).mul hu1
  let Ju : (F →L[ℝ] F)ˣ := hJ_unit.unit
  let Jinv : F →L[ℝ] F := ↑(Ju⁻¹)
  have hJinv_J : Jinv * J = 1 := by
    change (↑(Ju⁻¹) : F →L[ℝ] F) * (↑Ju : F →L[ℝ] F) = 1
    exact Ju.inv_mul
  have hmul_int_left : ∀ (M : F →L[ℝ] F) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      M * (∫ r in a..b, U r) = ∫ r in a..b, M * U r := by
    intro M a b ha hb
    exact ((ContinuousLinearMap.mul ℝ (F →L[ℝ] F) M).intervalIntegral_comp_comm
      (hU_int' a b ha hb)).symm
  have hmul_int_right : ∀ (M : F →L[ℝ] F) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      (∫ r in a..b, U r) * M = ∫ r in a..b, U r * M := by
    intro M a b ha hb
    exact (((ContinuousLinearMap.mul ℝ (F →L[ℝ] F)).flip M).intervalIntegral_comp_comm
      (hU_int' a b ha hb)).symm
  have hcomm_J : ∀ s : ℝ, 0 ≤ s → U s * J = J * U s := by
    intro s hs
    dsimp only [J]
    rw [hmul_int_left (U s) 0 δ le_rfl hδ_pos.le, hmul_int_right (U s) 0 δ le_rfl hδ_pos.le]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hδ_pos.le] at hr
    rw [← hsemi s r hs hr.1, ← hsemi r s hr.1 hs, add_comm]
  let L : F →L[ℝ] F := Jinv * (U δ - 1)
  have hU_int_eq : ∀ τ : ℝ, 0 ≤ τ → U τ = 1 + ∫ s in (0 : ℝ)..τ, L * U s := by
    intro τ hτ
    have h1 : U τ * J = ∫ s in τ..(δ + τ), U s := by
      dsimp only [J]
      rw [hmul_int_left (U τ) 0 δ le_rfl hδ_pos.le]
      have hcongr : (∫ r in (0 : ℝ)..δ, U τ * U r) = ∫ r in (0 : ℝ)..δ, U (r + τ) := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [Set.uIcc_of_le hδ_pos.le] at hr
        rw [← hsemi τ r hτ hr.1, add_comm]
      rw [hcongr, intervalIntegral.integral_comp_add_right (fun s => U s) τ, zero_add]
    have h2 : U δ * (∫ s in (0 : ℝ)..τ, U s) = ∫ s in δ..(τ + δ), U s := by
      rw [hmul_int_left (U δ) 0 τ le_rfl hτ]
      have hcongr : (∫ s in (0 : ℝ)..τ, U δ * U s) = ∫ s in (0 : ℝ)..τ, U (s + δ) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le hτ] at hs
        rw [← hsemi δ s hδ_pos.le hs.1, add_comm]
      rw [hcongr, intervalIntegral.integral_comp_add_right (fun s => U s) δ, zero_add]
    have hadj1 : (∫ s in (0 : ℝ)..τ, U s) + (∫ s in τ..(τ + δ), U s) =
        ∫ s in (0 : ℝ)..(τ + δ), U s :=
      intervalIntegral.integral_add_adjacent_intervals
        (hU_int' 0 τ le_rfl hτ) (hU_int' τ (τ + δ) hτ (add_nonneg hτ hδ_pos.le))
    have hadj2 : (∫ s in (0 : ℝ)..δ, U s) + (∫ s in δ..(τ + δ), U s) =
        ∫ s in (0 : ℝ)..(τ + δ), U s :=
      intervalIntegral.integral_add_adjacent_intervals
        (hU_int' 0 δ le_rfl hδ_pos.le) (hU_int' δ (τ + δ) hδ_pos.le (add_nonneg hτ hδ_pos.le))
    have hJ_sub : J * (U τ - 1) = (U δ - 1) * ∫ s in (0 : ℝ)..τ, U s := by
      rw [mul_sub, mul_one, ← hcomm_J τ hτ, sub_mul, one_mul, h1, h2, add_comm δ τ]
      have heq_adj : (∫ s in (0 : ℝ)..τ, U s) + (∫ s in τ..(τ + δ), U s) =
          J + ∫ s in δ..(τ + δ), U s := hadj1.trans hadj2.symm
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (∫ s in τ..(τ + δ), U s), heq_adj,
        add_comm])
    have hU_sub : U τ - 1 = L * ∫ s in (0 : ℝ)..τ, U s := by
      calc U τ - 1 = (Jinv * J) * (U τ - 1) := by rw [hJinv_J, one_mul]
        _ = Jinv * (J * (U τ - 1)) := mul_assoc _ _ _
        _ = Jinv * ((U δ - 1) * ∫ s in (0 : ℝ)..τ, U s) := by rw [hJ_sub]
        _ = L * ∫ s in (0 : ℝ)..τ, U s := (mul_assoc _ _ _).symm
    rw [hmul_int_left L 0 τ le_rfl hτ] at hU_sub
    exact eq_add_of_sub_eq' hU_sub
  let g : ℝ → F →L[ℝ] F := fun s => L * U (max 0 s)
  have hg_cont : Continuous g := by
    have hU_max : Continuous (fun s : ℝ => U (max 0 s)) :=
      hU_cont.comp_continuous (continuous_const.max continuous_id) fun s => le_max_left 0 s
    exact (ContinuousLinearMap.mul ℝ (F →L[ℝ] F) L).continuous.comp hU_max
  let Uext : ℝ → F →L[ℝ] F := fun t => (1 : F →L[ℝ] F) + ∫ s in (0 : ℝ)..t, g s
  have hUext_eq : ∀ τ : ℝ, 0 ≤ τ → Uext τ = U τ := by
    intro τ hτ
    dsimp only [Uext]
    rw [hU_int_eq τ hτ]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hτ] at hs
    dsimp only [g]
    rw [max_eq_right hs.1]
  have hU_deriv_pos : ∀ τ ∈ Set.Ioi (0 : ℝ), HasDerivAt U (L * U τ) τ := by
    intro τ hτ
    have hftc : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, g s) (g τ) τ :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 τ)
        (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 τ)) hg_cont.continuousAt
    have h1 : HasDerivAt Uext (g τ) τ := hftc.const_add (1 : F →L[ℝ] F)
    have hgτ : g τ = L * U τ := by
      dsimp only [g]
      rw [max_eq_right (le_of_lt hτ)]
    rw [hgτ] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hτ] with t ht
    exact (hUext_eq t (le_of_lt ht)).symm
  let Eneg : ℝ → F →L[ℝ] F := fun t => NormedSpace.exp ((-t) • L)
  have hEneg_cont : Continuous Eneg :=
    NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)
  have hEneg_deriv : ∀ τ : ℝ, HasDerivAt Eneg (-(Eneg τ * L)) τ := by
    intro τ
    have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (-L)))
        (NormedSpace.exp (τ • (-L)) * (-L)) τ :=
      hasDerivAt_exp_smul_const (-L) τ
    have heq : (fun t : ℝ => NormedSpace.exp (t • (-L))) = Eneg := by
      funext t
      dsimp only [Eneg]
      rw [smul_neg, neg_smul]
    rw [heq] at h1
    have hval : NormedSpace.exp (τ • (-L)) * (-L) = -(Eneg τ * L) := by
      dsimp only [Eneg]
      rw [smul_neg, neg_smul, mul_neg]
    rwa [hval] at h1
  let G : ℝ → F →L[ℝ] F := fun t => Eneg t * U t
  have hG_cont : ContinuousOn G (Set.Ici 0) :=
    hEneg_cont.continuousOn.mul hU_cont
  have hG_deriv_pos : ∀ τ ∈ Set.Ioi (0 : ℝ), HasDerivAt G 0 τ := by
    intro τ hτ
    have hd := (hEneg_deriv τ).mul (hU_deriv_pos τ hτ)
    have hzero : -(Eneg τ * L) * U τ + Eneg τ * (L * U τ) = 0 := by
      rw [neg_mul, mul_assoc, neg_add_cancel]
    rwa [hzero] at hd
  have hG_diff_on : DifferentiableOn ℝ G (Set.Ioi 0) := fun τ hτ =>
    (hG_deriv_pos τ hτ).differentiableAt.differentiableWithinAt
  have hG_const_pos : ∀ τ₁ ∈ Set.Ioi (0 : ℝ), ∀ τ₂ ∈ Set.Ioi (0 : ℝ), G τ₁ = G τ₂ := by
    intro τ₁ hτ₁ τ₂ hτ₂
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hG_diff_on
      (fun t ht => (hG_deriv_pos t ht).deriv) hτ₁ hτ₂
  have hG0 : G 0 = 1 := by
    dsimp only [G, Eneg]
    rw [neg_zero, zero_smul, NormedSpace.exp_zero, hU0, one_mul]
  have hG_eq_one : ∀ τ : ℝ, 0 ≤ τ → G τ = 1 := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · exact hG0
    · have hseq_lim : Tendsto (fun n : ℕ => τ / ((n : ℝ) + 1)) atTop (𝓝[Set.Ici 0] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n => div_nonneg hτ_pos.le (by positivity)⟩
        exact tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hG_seq : Tendsto (fun n : ℕ => G (τ / ((n : ℝ) + 1))) atTop (𝓝 (G 0)) :=
        (hG_cont 0 h0_mem).tendsto.comp hseq_lim
      have hG_seq_const : (fun n : ℕ => G (τ / ((n : ℝ) + 1))) = fun _ : ℕ => G τ := by
        funext n
        exact hG_const_pos _ (div_pos hτ_pos (by positivity)) τ hτ_pos
      rw [hG_seq_const, hG0] at hG_seq
      exact tendsto_nhds_unique tendsto_const_nhds hG_seq
  refine ⟨L, fun τ hτ => ?_⟩
  have h1 : NormedSpace.exp (τ • L) * (Eneg τ * U τ) = NormedSpace.exp (τ • L) * 1 :=
    congrArg (NormedSpace.exp (τ • L) * ·) (hG_eq_one τ hτ)
  have hexp_inv : NormedSpace.exp (τ • L) * Eneg τ = 1 := by
    dsimp only [Eneg]
    have hcomm : Commute (τ • L) ((-τ) • L) :=
      ((Commute.refl L).smul_left τ).smul_right (-τ)
    rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]
  rw [← mul_assoc, hexp_inv, one_mul, mul_one] at h1
  exact h1

/-- From a discrete power bound `‖V^n‖ ≤ C₂ * exp(-(a + γ) n)` on the inverse `V` of `exp L`,
derive the continuous-time shifted exponential decay
`‖exp((-r) • (L - a • id)) f‖ ≤ C_exp * exp(-γ r) * ‖f‖` for all `r ≥ 0`. -/
theorem exists_shifted_exp_decay {L V : F →L[ℝ] F} {a gamma_exp C₂ : ℝ}
    (hC₂ : 0 < C₂) (hgamma : 0 < gamma_exp)
    (hLV : NormedSpace.exp L * V = 1)
    (hV_pow : ∀ n : ℕ, ‖V ^ n‖ ≤ C₂ * Real.exp (-(a + gamma_exp) * (n : ℝ))) :
    ∃ C_exp : ℝ, 0 < C_exp ∧ ∀ (r : ℝ), 0 ≤ r → ∀ f : F,
      ‖NormedSpace.exp ((-r) • (L - a • ContinuousLinearMap.id ℝ F)) f‖ ≤
        C_exp * Real.exp (-gamma_exp * r) * ‖f‖ := by
  let +nondep : NormedAlgebra ℚ (F →L[ℝ] F) := .restrictScalars ℚ ℝ (F →L[ℝ] F)
  have hV_eq : V = NormedSpace.exp (-L) := by
    have h1 : NormedSpace.exp (-L) * (NormedSpace.exp L * V) = NormedSpace.exp (-L) * 1 :=
      congrArg (NormedSpace.exp (-L) * ·) hLV
    have hexp : NormedSpace.exp (-L) * NormedSpace.exp L = 1 := by
      rw [← NormedSpace.exp_add_of_commute (Commute.refl L).neg_left, neg_add_cancel,
        NormedSpace.exp_zero]
    rwa [← mul_assoc, hexp, one_mul, mul_one] at h1
  let M : F →L[ℝ] F := L - a • ContinuousLinearMap.id ℝ F
  have hexp_negM : NormedSpace.exp (-M) = Real.exp a • V := by
    have hnegM : -M = -L + algebraMap ℝ (F →L[ℝ] F) a := by
      dsimp only [M]
      rw [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def, neg_sub, sub_eq_add_neg,
        add_comm]
    rw [hnegM, NormedSpace.exp_add_of_commute (Algebra.commute_algebraMap_right a (-L)), ← hV_eq]
    have halg : NormedSpace.exp (algebraMap ℝ (F →L[ℝ] F) a) =
        algebraMap ℝ (F →L[ℝ] F) (Real.exp a) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.map_exp (algebraMap ℝ (F →L[ℝ] F))
        (continuous_algebraMap ℝ (F →L[ℝ] F)) a).symm
    rw [halg, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  have hcont_s : Continuous (fun s : ℝ => ‖NormedSpace.exp ((-s) • M)‖) :=
    (NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)).norm
  rcases isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
      hcont_s.continuousOn with ⟨Bs, hBs⟩
  let B₁ : ℝ := max 1 Bs
  have hB₁_pos : 0 < B₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 Bs)
  have hB₁_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖NormedSpace.exp ((-s) • M)‖ ≤ B₁ := fun s hs =>
    (Real.le_norm_self _).trans ((hBs s hs).trans (le_max_right 1 Bs))
  let C_exp : ℝ := B₁ * C₂ * Real.exp gamma_exp
  have hC_exp_pos : 0 < C_exp := by positivity
  refine ⟨C_exp, hC_exp_pos, fun r hr f => ?_⟩
  let n : ℕ := ⌊r⌋₊
  let s : ℝ := r - (n : ℝ)
  have hs_nonneg : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le hr)
  have hs_le_one : s ≤ 1 := by
    have hlt : r < (n : ℝ) + 1 := Nat.lt_floor_add_one r
    dsimp only [s]
    linarith
  have hr_decomp : (-r) • M = (-s) • M + (n : ℕ) • (-M) := by
    have h1 : (-r) • M = (-s) • M + (-(n : ℝ)) • M := by
      rw [← add_smul]
      congr 1
      dsimp only [s]
      ring
    have h2 : (-(n : ℝ)) • M = (n : ℝ) • (-M) := by
      rw [neg_smul, smul_neg]
    rw [h1, h2, Nat.cast_smul_eq_nsmul]
  have hcomm_sn : Commute ((-s) • M) ((n : ℕ) • (-M)) :=
    (((Commute.refl M).neg_right).smul_left (-s)).smul_right n
  have hexp_r : NormedSpace.exp ((-r) • M) =
      NormedSpace.exp ((-s) • M) * (Real.exp a ^ n • V ^ n) := by
    rw [hr_decomp, NormedSpace.exp_add_of_commute hcomm_sn, NormedSpace.exp_nsmul, hexp_negM,
      smul_pow]
  have hpow_norm : ‖(Real.exp a ^ n • V ^ n) f‖ ≤ C₂ * Real.exp (-gamma_exp * (n : ℝ)) * ‖f‖ := by
    rw [smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (pow_pos (Real.exp_pos a) n)]
    have hexp_prod : Real.exp a ^ n * Real.exp (-(a + gamma_exp) * (n : ℝ)) =
        Real.exp (-gamma_exp * (n : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    calc Real.exp a ^ n * ‖(V ^ n) f‖
        ≤ Real.exp a ^ n * (‖V ^ n‖ * ‖f‖) :=
          mul_le_mul_of_nonneg_left ((V ^ n).le_opNorm f) (pow_nonneg (Real.exp_nonneg a) n)
      _ ≤ Real.exp a ^ n * ((C₂ * Real.exp (-(a + gamma_exp) * (n : ℝ))) * ‖f‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hV_pow n) (norm_nonneg f))
            (pow_nonneg (Real.exp_nonneg a) n)
      _ = C₂ * (Real.exp a ^ n * Real.exp (-(a + gamma_exp) * (n : ℝ))) * ‖f‖ := by ring
      _ = C₂ * Real.exp (-gamma_exp * (n : ℝ)) * ‖f‖ := by rw [hexp_prod]
  have hexp_n_le : Real.exp (-gamma_exp * (n : ℝ)) ≤
      Real.exp gamma_exp * Real.exp (-gamma_exp * r) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hr_eq : r = (n : ℝ) + s := by dsimp only [s]; ring
    rw [hr_eq]
    nlinarith [hgamma, hs_le_one]
  rw [hexp_r]
  change ‖(NormedSpace.exp ((-s) • M)) ((Real.exp a ^ n • V ^ n) f)‖ ≤ _
  calc ‖NormedSpace.exp ((-s) • M) ((Real.exp a ^ n • V ^ n) f)‖
      ≤ ‖NormedSpace.exp ((-s) • M)‖ * ‖(Real.exp a ^ n • V ^ n) f‖ :=
        (NormedSpace.exp ((-s) • M)).le_opNorm _
    _ ≤ B₁ * (C₂ * Real.exp (-gamma_exp * (n : ℝ)) * ‖f‖) :=
        mul_le_mul (hB₁_bound s ⟨hs_nonneg, hs_le_one⟩) hpow_norm (norm_nonneg _) hB₁_pos.le
    _ ≤ B₁ * (C₂ * (Real.exp gamma_exp * Real.exp (-gamma_exp * r)) * ‖f‖) := by
        gcongr
    _ = C_exp * Real.exp (-gamma_exp * r) * ‖f‖ := by
        dsimp only [C_exp]
        ring

end FiniteDimSemigroup

end NavierStokesPrevalence.FredholmRiesz
