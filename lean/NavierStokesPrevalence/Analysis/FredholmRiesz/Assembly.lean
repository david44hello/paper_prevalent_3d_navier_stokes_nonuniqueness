-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.FredholmRiesz.Complexify
public import NavierStokesPrevalence.Analysis.FredholmRiesz.Spectrum
public import NavierStokesPrevalence.Analysis.FredholmRiesz.RieszProj
public import NavierStokesPrevalence.Analysis.FredholmRiesz.Semigroup

@[expose] public section

namespace NavierStokesPrevalence.FredholmRiesz

open Filter Topology Metric Complexify

/-! # Abstract Hilbert-space assembly of the analytic Fredholm & Riesz spectral split -/

private lemma complexifyCLM_injective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S T : H →L[ℝ] H} (h : complexifyCLM S = complexifyCLM T) : S = T := by
  apply ContinuousLinearMap.ext
  intro x
  have hx := congrArg (fun M => (M (inl x)).re) h
  simpa using hx

private lemma semigroup_nat_pow {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T : ℝ → H →L[ℝ] H} (hT0 : T 0 = ContinuousLinearMap.id ℝ H)
    (hsemi : ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → T (τ₁ + τ₂) = (T τ₁).comp (T τ₂))
    (n : ℕ) :
    T (n : ℝ) = (T 1) ^ n := by
  induction n with
  | zero =>
      rw [Nat.cast_zero, hT0, pow_zero]
      rfl
  | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, hsemi (k : ℝ) 1 (Nat.cast_nonneg k) zero_le_one,
        ih, pow_succ]
      rfl

/-- Abstract Hilbert-space version of `analytic_fredholm_riesz_proved`. -/
theorem abstract_analytic_fredholm_riesz
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    ∀ (T : ℝ → H →L[ℝ] H) (T0 : H →L[ℝ] H),
      T 0 = ContinuousLinearMap.id ℝ H →
      (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → T (τ₁ + τ₂) = (T τ₁).comp (T τ₂)) →
      (∀ u : H, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0)) →
      ‖T0‖ ≤ Real.exp (-(1 : ℝ) / 4) →
      IsCompactOperator (T 1 - T0) →
      ∃ specRadii : Set ℝ, specRadii.Countable ∧
        ∀ a : ℝ, -(1 : ℝ) / 4 < a → Real.exp a ∉ specRadii →
          ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
            (_ : FiniteDimensional ℝ F) (embed : F →ₗᵢ[ℝ] H) (Q : H →L[ℝ] F) (L : F →L[ℝ] F)
            (C_slow delta0 C_exp gamma_exp : ℝ),
            0 < C_slow ∧ 0 < delta0 ∧ 0 < C_exp ∧ 0 < gamma_exp ∧
            (∀ f : F, Q (embed f) = f) ∧
            (∀ τ : ℝ, 0 ≤ τ → ∀ u : H, T τ (embed (Q u)) = embed (Q (T τ u))) ∧
            (∀ (n : ℕ) (u : H),
              ‖T (n : ℝ) (u - embed (Q u))‖ ≤
                C_slow * Real.exp ((a - delta0) * (n : ℝ)) * ‖u‖) ∧
            (∀ (τ : ℝ), 0 ≤ τ → ∀ (f : F),
              T τ (embed f) = embed (NormedSpace.exp (τ • L) f)) ∧
            (∀ (r : ℝ), 0 ≤ r → ∀ f : F,
              ‖NormedSpace.exp ((-r) • (L - a • ContinuousLinearMap.id ℝ F)) f‖ ≤
                C_exp * Real.exp (-gamma_exp * r) * ‖f‖) := by
  intro T T0 hT0_id hT_semi hT_cont hT0_norm hK_comp
  let q : ℝ := Real.exp (-(1 : ℝ) / 4)
  have hq_pos : 0 < q := Real.exp_pos _
  let A : H →L[ℝ] H := T 1
  let A_C : Complexify H →L[ℂ] Complexify H := complexifyCLM A
  let T0_C : Complexify H →L[ℂ] Complexify H := complexifyCLM T0
  have hT0_C_norm : ‖T0_C‖ ≤ q := by
    dsimp only [T0_C, q]
    rwa [norm_complexifyCLM]
  have hK_C_comp : IsCompactOperator (A_C - T0_C) := by
    dsimp only [A_C, T0_C]
    rw [← complexifyCLM_sub]
    exact isCompactOperator_complexifyCLM hK_comp
  let specRadii : Set ℝ := (fun z : ℂ => ‖z‖) '' { z ∈ spectrum ℂ A_C | q < ‖z‖ }
  refine ⟨specRadii, countable_specRadii hq_pos.le hT0_C_norm hK_C_comp, ?_⟩
  intro a ha hexp_a
  let ρ : ℝ := Real.exp a
  have hρ_pos : 0 < ρ := Real.exp_pos a
  have hqρ : q < ρ := Real.exp_lt_exp.mpr ha
  rcases exists_annulus_resolventSet hqρ hexp_a with ⟨δ_ann, hδ_pos, hq_sub, hann⟩
  have hρ_sub_pos : 0 < ρ - δ_ann := lt_trans hq_pos hq_sub
  have hρ_sub_lt : ρ - δ_ann < Real.exp a := by dsimp only [ρ]; linarith
  have hlog_lt_a : Real.log (ρ - δ_ann) < a := by
    rw [← Real.log_exp a]
    exact Real.log_lt_log hρ_sub_pos hρ_sub_lt
  let delta0 : ℝ := (a - Real.log (ρ - δ_ann)) / 2
  have hdelta0_pos : 0 < delta0 := by dsimp only [delta0]; linarith
  let ρ₁ : ℝ := Real.exp (a - delta0)
  have hρ₁_pos : 0 < ρ₁ := Real.exp_pos _
  have hρ₁_lt_ρ : ρ₁ < ρ := Real.exp_lt_exp.mpr (by linarith)
  have hρ_sub_le_ρ₁ : ρ - δ_ann ≤ ρ₁ := by
    rw [← Real.exp_log hρ_sub_pos]
    apply Real.exp_le_exp.mpr
    dsimp only [delta0]
    linarith
  have hρ_add_gt : Real.exp a < ρ + δ_ann := by dsimp only [ρ]; linarith
  have ha_lt_log : a < Real.log (ρ + δ_ann) := by
    rw [← Real.log_exp a]
    exact Real.log_lt_log hρ_pos hρ_add_gt
  let gamma_exp : ℝ := (Real.log (ρ + δ_ann) - a) / 2
  have hgamma_pos : 0 < gamma_exp := by dsimp only [gamma_exp]; linarith
  let ρ₂ : ℝ := Real.exp (a + gamma_exp)
  have hρ₂_pos : 0 < ρ₂ := Real.exp_pos _
  have hρ_lt_ρ₂ : ρ < ρ₂ := Real.exp_lt_exp.mpr (by linarith)
  have hρ₂_le_add : ρ₂ ≤ ρ + δ_ann := by
    rw [← Real.exp_log (by linarith : 0 < ρ + δ_ann)]
    apply Real.exp_le_exp.mpr
    dsimp only [gamma_exp]
    linarith
  have hann₁ : ∀ z : ℂ, ρ₁ ≤ ‖z‖ → ‖z‖ ≤ ρ → z ∈ resolventSet ℂ A_C := fun z hz1 hz2 =>
    hann z (le_trans hρ_sub_le_ρ₁ hz1) (le_trans hz2 (by linarith))
  have hann₂ : ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ ≤ ρ₂ → z ∈ resolventSet ℂ A_C := fun z hz1 hz2 =>
    hann z (le_trans (by linarith) hz1) (le_trans hz2 hρ₂_le_add)
  have hS_ρ : Metric.sphere (0 : ℂ) ρ ⊆ resolventSet ℂ A_C := fun z hz => by
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact hann₂ z (le_of_eq hz.symm) (hz.le.trans hρ_lt_ρ₂.le)
  have hS_ρ₂ : Metric.sphere (0 : ℂ) ρ₂ ⊆ resolventSet ℂ A_C := fun z hz => by
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact hann₂ z (hρ_lt_ρ₂.le.trans (le_of_eq hz.symm)) hz.le
  let E_C : Complexify H →L[ℂ] Complexify H := rieszSlow A_C ρ
  let P_C : Complexify H →L[ℂ] Complexify H := rieszFast A_C ρ
  let S_C : Complexify H →L[ℂ] Complexify H := rieszFastInv A_C ρ ρ₂
  let E_real : H →L[ℝ] H := realPartOp E_C
  let P_real : H →L[ℝ] H := realPartOp P_C
  let S_real : H →L[ℝ] H := realPartOp S_C
  have hE_C : complexifyCLM E_real = E_C :=
    complexifyCLM_realPartOp (conjOp_rieszSlow A hρ_pos hS_ρ)
  have hP_C : complexifyCLM P_real = P_C :=
    complexifyCLM_realPartOp (conjOp_rieszFast A hρ_pos hS_ρ)
  have hS_C : complexifyCLM S_real = S_C :=
    complexifyCLM_realPartOp (conjOp_rieszFastInv A hρ_pos hρ₂_pos hS_ρ hS_ρ₂)
  have hE_eq_sub : E_real = ContinuousLinearMap.id ℝ H - P_real := by
    apply complexifyCLM_injective
    rw [complexifyCLM_sub, complexifyCLM_id, hE_C, hP_C]
    dsimp only [E_C, P_C, rieszFast]
    change rieszSlow A_C ρ = 1 - (1 - rieszSlow A_C ρ)
    abel
  have hP_idem : P_real.comp P_real = P_real := by
    apply complexifyCLM_injective
    rw [complexifyCLM_comp, hP_C]
    exact rieszFast_idem hρ_pos hρ_lt_ρ₂ hann₂
  have hT_comm_P : ∀ τ : ℝ, 0 ≤ τ → (T τ).comp P_real = P_real.comp (T τ) := by
    intro τ hτ
    have hTA : (T τ).comp A = A.comp (T τ) := by
      dsimp only [A]
      rw [← hT_semi τ 1 hτ zero_le_one, ← hT_semi 1 τ zero_le_one hτ, add_comm]
    have hTA_C : complexifyCLM (T τ) * A_C = A_C * complexifyCLM (T τ) := by
      change (complexifyCLM (T τ)).comp A_C = A_C.comp (complexifyCLM (T τ))
      dsimp only [A_C]
      rw [← complexifyCLM_comp, ← complexifyCLM_comp, hTA]
    apply complexifyCLM_injective
    rw [complexifyCLM_comp, complexifyCLM_comp, hP_C]
    exact comm_rieszFast hTA_C hρ_pos.le hS_ρ
  have hAS : A.comp S_real = P_real := by
    apply complexifyCLM_injective
    rw [complexifyCLM_comp, hS_C, hP_C]
    exact mul_rieszFastInv hρ_pos hρ_lt_ρ₂ hann₂
  have hPS : P_real.comp S_real = S_real := by
    apply complexifyCLM_injective
    rw [complexifyCLM_comp, hP_C, hS_C]
    dsimp only [P_C, S_C, rieszFastInv]
    change rieszFast A_C ρ * (rieszFast A_C ρ * rieszInvInt A_C ρ₂ 1) = _
    rw [← mul_assoc, rieszFast_idem hρ_pos hρ_lt_ρ₂ hann₂]
  have hP_comp : IsCompactOperator P_real :=
    isCompactOperator_realPartOp
      (isCompactOperator_rieszFast hq_pos.le hT0_C_norm hK_C_comp hqρ hS_ρ)
  rcases exists_slow_pow_bound hρ₁_pos hρ₁_lt_ρ.le hann₁ with ⟨C_slow, hC_slow_pos, hslow_C⟩
  rcases exists_fast_inv_pow_bound hρ_pos hρ_lt_ρ₂ hann₂ with ⟨C₂, hC₂_pos, hfast_C⟩
  let F_sub : Submodule ℝ H := LinearMap.range P_real.toLinearMap
  let F : Type := ↥F_sub
  let embed : F →ₗᵢ[ℝ] H := F_sub.subtypeₗᵢ
  let Q : H →L[ℝ] F := P_real.codRestrict F_sub (fun u => ⟨u, rfl⟩)
  have hembed_Q : ∀ u : H, embed (Q u) = P_real u := fun _ => rfl
  have hP_embed : ∀ f : F, P_real (embed f) = embed f := by
    intro f
    rcases f.2 with ⟨u₀, hu₀⟩
    change P_real f.1 = f.1
    rw [← hu₀]
    exact congrArg (fun M : H →L[ℝ] H => M u₀) hP_idem
  have hQ_embed : ∀ f : F, Q (embed f) = f := by
    intro f
    apply Subtype.ext
    exact hP_embed f
  have hF_fd : FiniteDimensional ℝ F := by
    have hid_comp : IsCompactOperator (_root_.id : F → F) := by
      have hc1 : IsCompactOperator (P_real.comp F_sub.subtypeL) :=
        hP_comp.comp_clm F_sub.subtypeL
      have hc2 : IsCompactOperator (Q ∘ (P_real.comp F_sub.subtypeL)) :=
        hc1.continuous_comp Q.continuous
      have heq : (Q ∘ (P_real.comp F_sub.subtypeL) : F → F) = _root_.id := by
        funext f
        change Q (P_real (embed f)) = f
        rw [hP_embed f, hQ_embed f]
      rwa [heq] at hc2
    exact FiniteDimensional.of_isCompactOperator_id hid_comp
  have : FiniteDimensional ℝ F := hF_fd
  have hT_Q_comm : ∀ τ : ℝ, 0 ≤ τ → ∀ u : H, T τ (embed (Q u)) = embed (Q (T τ u)) := by
    intro τ hτ u
    rw [hembed_Q, hembed_Q]
    exact congrArg (fun M : H →L[ℝ] H => M u) (hT_comm_P τ hτ)
  have hslow_real : ∀ (n : ℕ) (u : H),
      ‖T (n : ℝ) (u - embed (Q u))‖ ≤
        C_slow * Real.exp ((a - delta0) * (n : ℝ)) * ‖u‖ := by
    intro n u
    have hsub_u : u - embed (Q u) = E_real u := by
      rw [hembed_Q, hE_eq_sub]
      rfl
    rw [hsub_u, semigroup_nat_pow hT0_id hT_semi n]
    change ‖((A ^ n).comp E_real) u‖ ≤ _
    have hnorm_eq : ‖(A ^ n).comp E_real‖ = ‖A_C ^ n * E_C‖ := by
      rw [← norm_complexifyCLM ((A ^ n).comp E_real), complexifyCLM_comp,
        complexifyCLM_pow, hE_C]
      rfl
    have hρ₁_pow : ρ₁ ^ n = Real.exp ((a - delta0) * (n : ℝ)) := by
      dsimp only [ρ₁]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    calc ‖((A ^ n).comp E_real) u‖
        ≤ ‖(A ^ n).comp E_real‖ * ‖u‖ := ((A ^ n).comp E_real).le_opNorm u
      _ ≤ (C_slow * ρ₁ ^ n) * ‖u‖ := by
          rw [hnorm_eq]
          exact mul_le_mul_of_nonneg_right (hslow_C n) (norm_nonneg u)
      _ = C_slow * Real.exp ((a - delta0) * (n : ℝ)) * ‖u‖ := by rw [hρ₁_pow]
  let U : ℝ → F →L[ℝ] F := fun τ => Q.comp ((T τ).comp F_sub.subtypeL)
  have hembed_U : ∀ τ : ℝ, 0 ≤ τ → ∀ f : F, embed (U τ f) = T τ (embed f) := by
    intro τ hτ f
    dsimp only [U]
    change embed (Q (T τ (embed f))) = T τ (embed f)
    rw [← hT_Q_comm τ hτ (embed f), hQ_embed f]
  have hU0 : U 0 = 1 := by
    apply ContinuousLinearMap.ext
    intro f
    apply embed.injective
    rw [hembed_U 0 le_rfl f, hT0_id]
    rfl
  have hU_semi : ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → U (τ₁ + τ₂) = U τ₁ * U τ₂ := by
    intro τ₁ τ₂ h₁ h₂
    apply ContinuousLinearMap.ext
    intro f
    apply embed.injective
    rw [hembed_U (τ₁ + τ₂) (add_nonneg h₁ h₂) f, hT_semi τ₁ τ₂ h₁ h₂,
      ContinuousLinearMap.comp_apply]
    change (T τ₁) ((T τ₂) (embed f)) = embed ((U τ₁) ((U τ₂) f))
    rw [← hembed_U τ₂ h₂ f, ← hembed_U τ₁ h₁ (U τ₂ f)]
  have hU_cont : ∀ f : F, ContinuousOn (fun τ : ℝ => U τ f) (Set.Ici 0) := fun f =>
    Q.continuous.comp_continuousOn (hT_cont (embed f))
  rcases exists_generator_of_semigroup hU0 hU_semi hU_cont with ⟨L, hU_exp⟩
  have hT_exp : ∀ (τ : ℝ), 0 ≤ τ → ∀ (f : F),
      T τ (embed f) = embed (NormedSpace.exp (τ • L) f) := by
    intro τ hτ f
    rw [← hembed_U τ hτ f, hU_exp τ hτ]
  let V : F →L[ℝ] F := Q.comp (S_real.comp F_sub.subtypeL)
  have hembed_V : ∀ f : F, embed (V f) = S_real (embed f) := by
    intro f
    change P_real (S_real (embed f)) = S_real (embed f)
    exact congrArg (fun M : H →L[ℝ] H => M (embed f)) hPS
  have hembed_V_pow : ∀ (n : ℕ), 1 ≤ n → ∀ f : F, embed ((V ^ n) f) = (S_real ^ n) (embed f) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    clear hn
    induction k with
    | zero =>
        intro f
        rw [zero_add, pow_one, pow_one]
        exact hembed_V f
    | succ m ih =>
        intro f
        rw [pow_succ' V (m + 1), pow_succ' S_real (m + 1)]
        change embed (V ((V ^ (m + 1)) f)) = S_real ((S_real ^ (m + 1)) (embed f))
        rw [hembed_V, ih]
  have hLV : NormedSpace.exp L * V = 1 := by
    have hexp1 : U 1 = NormedSpace.exp L := by
      simpa only [one_smul] using hU_exp 1 zero_le_one
    rw [← hexp1]
    apply ContinuousLinearMap.ext
    intro f
    apply embed.injective
    change embed ((U 1) (V f)) = embed ((1 : F →L[ℝ] F) f)
    rw [hembed_U 1 zero_le_one (V f), hembed_V f]
    change (A.comp S_real) (embed f) = embed f
    rw [hAS, hP_embed f]
  let C₂' : ℝ := max 1 C₂
  have hC₂'_pos : 0 < C₂' := lt_of_lt_of_le zero_lt_one (le_max_left 1 C₂)
  have hV_pow_bound : ∀ n : ℕ, ‖V ^ n‖ ≤ C₂' * Real.exp (-(a + gamma_exp) * (n : ℝ)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [pow_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      exact ContinuousLinearMap.norm_id_le.trans (le_max_left 1 C₂)
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hS_norm : ‖S_real ^ n‖ = ‖S_C ^ n‖ := by
        rw [← norm_complexifyCLM (S_real ^ n), complexifyCLM_pow, hS_C]
      have hρ₂_inv_pow : (ρ₂⁻¹) ^ n = Real.exp (-(a + gamma_exp) * (n : ℝ)) := by
        dsimp only [ρ₂]
        rw [← Real.exp_neg, ← Real.exp_nat_mul]
        congr 1
        ring
      have hVn_le_Sn : ‖V ^ n‖ ≤ ‖S_real ^ n‖ := by
        refine (V ^ n).opNorm_le_bound (norm_nonneg _) fun f => ?_
        rw [← embed.norm_map ((V ^ n) f), hembed_V_pow n hn1 f]
        exact ((S_real ^ n).le_opNorm (embed f)).trans_eq (by rw [embed.norm_map])
      calc ‖V ^ n‖ ≤ ‖S_real ^ n‖ := hVn_le_Sn
        _ = ‖S_C ^ n‖ := hS_norm
        _ ≤ C₂ * (ρ₂⁻¹) ^ n := hfast_C n hn1
        _ ≤ C₂' * (ρ₂⁻¹) ^ n :=
            mul_le_mul_of_nonneg_right (le_max_right 1 C₂)
              (pow_nonneg (inv_nonneg.mpr hρ₂_pos.le) n)
        _ = C₂' * Real.exp (-(a + gamma_exp) * (n : ℝ)) := by rw [hρ₂_inv_pow]
  rcases exists_shifted_exp_decay hC₂'_pos hgamma_pos hLV hV_pow_bound with
    ⟨C_exp, hC_exp_pos, hexp_decay⟩
  exact ⟨F, inferInstance, inferInstance, hF_fd, embed, Q, L,
    C_slow, delta0, C_exp, gamma_exp,
    hC_slow_pos, hdelta0_pos, hC_exp_pos, hgamma_pos,
    hQ_embed, hT_Q_comm, hslow_real, hT_exp, hexp_decay⟩

end NavierStokesPrevalence.FredholmRiesz
