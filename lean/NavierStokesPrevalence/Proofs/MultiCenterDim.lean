-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.EnergySpace
public import NavierStokesPrevalence.Analysis.Profile
public import NavierStokesPrevalence.Defs.NavierStokes
public import NavierStokesPrevalence.Defs.CitedCIJP
public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Proofs.EnergySpaceProps
public import NavierStokesPrevalence.Proofs.LebesgueDiff
public import NavierStokesPrevalence.Proofs.HaarNullPrevalence
public import NavierStokesPrevalence.Proofs.HausdorffDim

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal NNReal Pointwise
open MeasureTheory Filter Topology

/-! ## Section 7: Multi-Center `L²((0, T) × ℝ³)` Separation, Countable `Ψ`, and `Corollary 7.1` -/

namespace LaneA

/-! ### Part 3: Multi-Center Quantitative `L²((0, T) × ℝ³)` Separation & `dimH` Lower Bound -/

/-- If `U₁, U₂ : SpaceTimeL2 T` have sections `(u₁ t).1, (u₂ t).1` for a.e. `t ∈ (0, T)`,
and `c₀ ≤ ‖u₁ t - u₂ t‖²` for every `t ∈ Icc a b ⊆ Ioo 0 T`, then `(b - a) * c₀ ≤ dist U₁ U₂ ^ 2`. -/
lemma spaceTimeL2_dist_sq_ge_of_Icc {T a b c0 : ℝ}
    (hab : a ≤ b) (hsub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) T) (_hc0 : 0 ≤ c0)
    {U1 U2 : SpaceTimeL2 T} {u1 u2 : ℝ → EnergySpace}
    (h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)), ∀ᵐ x : Space3, U1 (t, x) = (u1 t).1 x)
    (h2 : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)), ∀ᵐ x : Space3, U2 (t, x) = (u2 t).1 x)
    (hlb : ∀ t ∈ Set.Icc a b, c0 ≤ ‖u1 t - u2 t‖ ^ 2) :
    (b - a) * c0 ≤ dist U1 U2 ^ 2 := by
  rw [dist_eq_norm, norm_sq_spaceTimeL2_eq_iterated]
  have hint_t : Integrable (fun t : ℝ => ∫ x : Space3, ‖(U1 - U2) (t, x)‖ ^ 2)
      (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
    ((Lp.memLp (U1 - U2)).norm.integrable_sq).integral_prod_left
  have hsub_ae := Measure.ae_ae_of_ae_prod (Lp.coeFn_sub U1 U2)
  have hsec_eq : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
      ∫ x : Space3, ‖(U1 - U2) (t, x)‖ ^ 2 = ‖u1 t - u2 t‖ ^ 2 := by
    filter_upwards [hsub_ae, h1, h2] with t hsubt h1t h2t
    have hx_eq : (fun x : Space3 => ‖(U1 - U2) (t, x)‖ ^ 2) =ᵐ[volume]
        (fun x : Space3 => ‖((u1 t - u2 t).1 : Space3 → Space3) x‖ ^ 2) := by
      filter_upwards [hsubt, h1t, h2t, Lp.coeFn_sub (u1 t).1 (u2 t).1] with x hx0 hx1 hx2 hx3
      have ha0 : (U1 - U2) (t, x) = U1 (t, x) - U2 (t, x) := hx0
      have hb0 : ((u1 t - u2 t).1 : Space3 → Space3) x = (u1 t).1 x - (u2 t).1 x := hx3
      rw [ha0, hx1, hx2, hb0]
    rw [integral_congr_ae hx_eq, integral_norm_sq_eq_norm_sq]
    rfl
  have hnn : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
      0 ≤ ∫ x : Space3, ‖(U1 - U2) (t, x)‖ ^ 2 :=
    Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _
  have hmono_set : ∫ t in Set.Icc a b, ∫ x : Space3, ‖(U1 - U2) (t, x)‖ ^ 2 ≤
      ∫ t in Set.Ioo (0 : ℝ) T, ∫ x : Space3, ‖(U1 - U2) (t, x)‖ ^ 2 :=
    setIntegral_mono_set hint_t (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
      (Eventually.of_forall hsub)
  have hint_Icc : Integrable (fun t : ℝ => ∫ x : Space3, ‖(U1 - U2) (t, x)‖ ^ 2)
      (volume.restrict (Set.Icc a b)) :=
    IntegrableOn.mono_set hint_t hsub
  have hsec_Icc : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      c0 ≤ ∫ x : Space3, ‖(U1 - U2) (t, x)‖ ^ 2 := by
    have hrest : volume.restrict (Set.Icc a b) ≤ volume.restrict (Set.Ioo (0 : ℝ) T) :=
      Measure.restrict_mono hsub le_rfl
    have hsec' := ae_mono hrest hsec_eq
    filter_upwards [ae_restrict_mem measurableSet_Icc, hsec'] with t ht heq
    rw [heq]
    exact hlb t ht
  have hconst_int : Integrable (fun _ : ℝ => c0) (volume.restrict (Set.Icc a b)) :=
    integrable_const c0
  have hlb_int : ∫ _t in Set.Icc a b, c0 ≤ ∫ t in Set.Icc a b, ∫ x : Space3, ‖(U1 - U2) (t, x)‖ ^ 2 :=
    integral_mono_ae hconst_int hint_Icc hsec_Icc
  have hvol_Icc : ∫ _t in Set.Icc a b, c0 = (b - a) * c0 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  linarith

/-- Positive pairwise separation lower bound `d_sep > 0` among distinct centers of
`SeparatedCenters m` (choosing `1` when `m ≤ 1` and the set of distinct center pairs is empty). -/
lemma exists_min_center_sep {m : ℕ} (cfg : SeparatedCenters m) :
    ∃ d_sep : ℝ, 0 < d_sep ∧ ∀ i j : Fin m, i ≠ j → d_sep ≤ dist (cfg.centers i) (cfg.centers j) := by
  classical
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 ≠ p.2
  by_cases hne : pairs.Nonempty
  · let dists : Finset ℝ := pairs.image fun p => dist (cfg.centers p.1) (cfg.centers p.2)
    have hne_d : dists.Nonempty := hne.image _
    refine ⟨dists.min' hne_d, ?_, ?_⟩
    · obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem dists hne_d)
      rw [← hpeq]
      have hij : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have hdisj := cfg.disjoint_balls p.1 p.2 hij
      have hne_c : cfg.centers p.1 ≠ cfg.centers p.2 := by
        intro heq
        have h1 : cfg.centers p.1 ∈ Metric.closedBall (cfg.centers p.1) (cfg.radii p.1) :=
          Metric.mem_closedBall_self (cfg.radii_pos p.1).le
        have h2 : cfg.centers p.1 ∈ Metric.closedBall (cfg.centers p.2) (cfg.radii p.2) := by
          rw [heq]; exact Metric.mem_closedBall_self (cfg.radii_pos p.2).le
        exact Set.disjoint_left.mp hdisj h1 h2
      exact dist_pos.mpr hne_c
    · intro i j hij
      exact Finset.min'_le dists _ (Finset.mem_image.mpr ⟨(i, j),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩)
  · refine ⟨1, one_pos, fun i j hij => ?_⟩
    exfalso
    exact hne ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩

/-- Four-term quadratic triangle inequality: `‖a + b + c + d‖² ≤ 4(‖a‖² + ‖b‖² + ‖c‖² + ‖d‖²)`. -/
private lemma norm_sq_add4_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 + 4 * ‖b‖ ^ 2 + 4 * ‖c‖ ^ 2 + 4 * ‖d‖ ^ 2 := by
  have h1 : ‖a + b + c + d‖ ≤ ‖a + b‖ + ‖c + d‖ := by
    have heq : a + b + c + d = (a + b) + (c + d) := by abel
    rw [heq]
    exact norm_add_le _ _
  have h2 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
  have h3 : ‖c + d‖ ≤ ‖c‖ + ‖d‖ := norm_add_le _ _
  have hsq1 : ‖a + b + c + d‖ ^ 2 ≤ (‖a + b‖ + ‖c + d‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsq2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hsq3 : ‖c + d‖ ^ 2 ≤ (‖c‖ + ‖d‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  nlinarith [sq_nonneg (‖a + b‖ - ‖c + d‖), sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖c‖ - ‖d‖)]

/-- Continuity of `multiApproxProfile c θ cfg b t` on all of `ℝ³`. -/
lemma continuous_multiApproxProfile (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1) (t : ℝ) :
    Continuous (multiApproxProfile c θ cfg b t) := by
  unfold multiApproxProfile
  exact continuous_finsetSum _ fun i _ =>
    (continuous_approxProfile c θ (cfg.radii_pos i) (b i).1 t).comp
      (continuous_id.sub continuous_const)

/-- Full assembly of `sec7_holder_and_dimH_lower_bound` (including the explicit `[-1, 1]^m`
solution family `u_fam` and quantitative space-time `L²` lower bound `c_T Δ^{(a+3/4)/(a-λ)}`)
from the Section 6/7 switched-limit solution family with centered remainder bounds. -/
theorem sec7_holder_and_dimH_lower_bound_of_bridges
    (c : CIJPProfileData) {a : ℝ} (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4)
    (θ : SmoothRadialCutoff) {m : ℕ} (hm : 1 ≤ m) (cfg : SeparatedCenters m)
    (psiAt : Fin m → EnergySpace) (g : EnergySpace)
    {M T0 : ℝ} (hM : 0 < M) (hT0 : 0 < T0) (_hT0_lt1 : T0 < 1)
    (hsols : ∀ b : Fin m → Set.Icc (-1 : ℝ) 1,
      ∃ (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
        IsGlobalSuitableLerayHopfSolution u gradU p (g + ∑ i : Fin m, psiAt i) ∧
        (∀ i : Fin m, ∀ R : ℝ, 1 ≤ R → ∀ t : ℝ, 0 < t → t ≤ T0 →
          ∫ y in Metric.ball (cfg.centers i) (R * Real.sqrt t),
            ‖(u t).1 y - multiApproxProfile c θ cfg b t y‖ ^ 2 ≤
              (M * R ^ ((1 : ℝ) / 2 + 2 * a) * t ^ (a + (1 : ℝ) / 4)) ^ 2)) :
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
  classical
  intro T hT
  choose u gradU p hLH hrem using hsols
  -- Embed each `u b` into `SpaceTimeL2 T`
  have hembed : ∀ b : Fin m → Set.Icc (-1 : ℝ) 1,
      ∃ U : SpaceTimeL2 T,
        ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
          ∀ᵐ x : Space3, U (t, x) = (u b t).1 x := fun b =>
    embed_solution_into_spaceTimeL2 hT (u b) (hLH b).weakContinuous
      ((hLH b).locallyBoundedEnergy T hT)
  choose U hU_sec using hembed
  have hU_mem : ∀ b : Fin m → Set.Icc (-1 : ℝ) 1,
      U b ∈ SolutionSetOn T (g + ∑ i : Fin m, psiAt i) := fun b =>
    ⟨u b, gradU b, p b, hLH b, hU_sec b⟩
  -- Constants independent of `b, b'`
  obtain ⟨R, hR1, hPhi_pos⟩ := c.Phi_nontrivial
  let IPhi : ℝ := ∫ z in Metric.ball (0 : Space3) R, ‖c.Phi z‖ ^ 2
  have hIPhi_pos : 0 < IPhi := hPhi_pos
  obtain ⟨C_Phi, hCPhi_pos, hPhi_dec⟩ := c.Phi_decay
  obtain ⟨d_sep, hd_sep_pos, hd_sep⟩ := exists_min_center_sep cfg
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos hR1
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  let T1 : ℝ := min T0 (min 1 ((d_sep / (2 * R)) ^ 2))
  have hT1_pos : 0 < T1 := lt_min hT0 (lt_min one_pos (by positivity))
  have hT1_le_T0 : T1 ≤ T0 := min_le_left _ _
  have hT1_le_1 : T1 ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hT1_sep : ∀ t : ℝ, 0 < t → t ≤ T1 → R * Real.sqrt t ≤ d_sep / 2 := by
    intro t ht ht1
    have hle : t ≤ (d_sep / (2 * R)) ^ 2 := ht1.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsq : Real.sqrt t ≤ d_sep / (2 * R) := by
      calc Real.sqrt t ≤ Real.sqrt ((d_sep / (2 * R)) ^ 2) := Real.sqrt_le_sqrt hle
        _ = d_sep / (2 * R) := Real.sqrt_sq (by positivity)
    calc R * Real.sqrt t ≤ R * (d_sep / (2 * R)) := mul_le_mul_of_nonneg_left hsq hR_pos.le
      _ = d_sep / 2 := by field_simp [hR_pos.ne']
  -- Volume constant for `B_{R√t}(x_i)`
  let V_ball : ℝ := Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1)
  have hV_ball_pos : 0 < V_ball := by
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hgam : 0 < Real.Gamma ((3 : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  have hvol_ball_eq : ∀ (x : Space3) {r : ℝ}, 0 < r →
      ((volume : Measure Space3) (Metric.ball x r)).toReal = r ^ 3 * V_ball := by
    intro x r hr
    rw [EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
  -- Remote drift constant and total quadratic error constant `C_err`
  let C_rem1 : ℝ := 2 * (m : ℝ) * C_Phi * (2 / d_sep) ^ 4
  have hC_rem1_nn : 0 ≤ C_rem1 := by positivity
  let C_other : ℝ := C_rem1 ^ 2 * (R ^ 3 * V_ball)
  have hC_other_nn : 0 ≤ C_other := by positivity
  let C_err : ℝ := 8 * (M * R ^ d) ^ 2 + 4 * C_other + 1
  have hC_err_pos : 0 < C_err := by positivity
  -- Key pointwise-in-time separation bound for `0 < t ≤ T1`
  have htime_lb : ∀ (b b' : Fin m → Set.Icc (-1 : ℝ) 1) (i : Fin m) {t : ℝ},
      0 < t → t ≤ T1 →
      |(b i).1 - (b' i).1| ^ 2 * IPhi * t ^ (2 * c.lam + (1 / 2 : ℝ)) -
          C_err * t ^ (2 * a + (1 / 2 : ℝ)) ≤
        4 * ‖u b t - u b' t‖ ^ 2 := by
    intro b b' i t ht ht1
    have ht_le_T0 : t ≤ T0 := ht1.trans hT1_le_T0
    have ht_le_1 : t ≤ 1 := ht1.trans hT1_le_1
    have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hRsq_le : R * Real.sqrt t ≤ d_sep / 2 := hT1_sep t ht ht1
    have hs_le : Real.sqrt t ≤ d_sep / 2 := by nlinarith
    let B : Set Space3 := Metric.ball (cfg.centers i) (R * Real.sqrt t)
    let Xi : Space3 → Space3 := fun y =>
      XMode c ((b i).1 - (b' i).1) t (y - cfg.centers i)
    let remOther : Space3 → Space3 := fun y =>
      ∑ j ∈ Finset.univ.erase i, XMode c ((b j).1 - (b' j).1) t (y - cfg.centers j)
    -- Algebraic decomposition of `multiApproxProfile b - multiApproxProfile b'`
    have hdecomp : ∀ y : Space3,
        multiApproxProfile c θ cfg b t y - multiApproxProfile c θ cfg b' t y =
          Xi y + remOther y := by
      intro y
      unfold multiApproxProfile
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin m,
          approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (y - cfg.centers j) -
            approxProfile c (θ.dilate (cfg.radii j)) (b' j).1 t (y - cfg.centers j) =
            XMode c ((b j).1 - (b' j).1) t (y - cfg.centers j) := by
        intro j
        simp only [approxProfile, XMode]
        module
      simp_rw [hterm]
      exact (Finset.add_sum_erase Finset.univ
        (fun j => XMode c ((b j).1 - (b' j).1) t (y - cfg.centers j)) (Finset.mem_univ i)).symm
    -- Bound `‖remOther y‖ ≤ C_rem1 * t^{λ + 3/2}` on `B`
    have hremOther_pw : ∀ y ∈ B, ‖remOther y‖ ≤ C_rem1 * t ^ (c.lam + (3 / 2 : ℝ)) := by
      intro y hy
      have hsum_le : ‖remOther y‖ ≤
          ∑ j ∈ Finset.univ.erase i, ‖XMode c ((b j).1 - (b' j).1) t (y - cfg.centers j)‖ :=
        norm_sum_le _ _
      have hterm_le : ∀ j ∈ Finset.univ.erase i,
          ‖XMode c ((b j).1 - (b' j).1) t (y - cfg.centers j)‖ ≤
            (2 * C_Phi * (2 / d_sep) ^ 4) * t ^ (c.lam + (3 / 2 : ℝ)) := by
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hdist_ij : d_sep ≤ dist (cfg.centers i) (cfg.centers j) := hd_sep i j hji.symm
        have hdist_yi : dist y (cfg.centers i) < R * Real.sqrt t := Metric.mem_ball.mp hy
        have hdist_yj : d_sep / 2 ≤ ‖y - cfg.centers j‖ := by
          rw [← dist_eq_norm]
          have htri := dist_triangle (cfg.centers i) y (cfg.centers j)
          rw [dist_comm (cfg.centers i) y] at htri
          linarith
        have hscaled_ge : (d_sep / 2) / Real.sqrt t ≤ ‖(Real.sqrt t)⁻¹ • (y - cfg.centers j)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left hdist_yj (inv_nonneg.mpr hs_pos.le)
        have hge1 : 1 ≤ ‖(Real.sqrt t)⁻¹ • (y - cfg.centers j)‖ := by
          have h1 : 1 ≤ (d_sep / 2) / Real.sqrt t := (one_le_div hs_pos).mpr hs_le
          exact h1.trans hscaled_ge
        have hphi_bd : ‖c.Phi ((Real.sqrt t)⁻¹ • (y - cfg.centers j))‖ ≤
            C_Phi * (2 / d_sep) ^ 4 * t ^ 2 := by
          have h1 := hPhi_dec _ hge1
          have hpow_le : ‖(Real.sqrt t)⁻¹ • (y - cfg.centers j)‖ ^ (-(4 : ℝ)) ≤
              ((d_sep / 2) / Real.sqrt t) ^ (-(4 : ℝ)) := by
            rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg (by positivity)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) 4)
              (Real.rpow_le_rpow (by positivity) hscaled_ge (by norm_num))
          have hpow_eq : ((d_sep / 2) / Real.sqrt t) ^ (-(4 : ℝ)) = (2 / d_sep) ^ 4 * t ^ 2 := by
            rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, div_pow, div_pow, inv_div, div_pow]
            have hsq4 : Real.sqrt t ^ 4 = t ^ 2 := by
              calc Real.sqrt t ^ 4 = (Real.sqrt t ^ 2) ^ 2 := by ring
                _ = t ^ 2 := by rw [Real.sq_sqrt ht.le]
            rw [hsq4]
            field_simp [hd_sep_pos.ne']
          calc ‖c.Phi ((Real.sqrt t)⁻¹ • (y - cfg.centers j))‖
              ≤ C_Phi * ‖(Real.sqrt t)⁻¹ • (y - cfg.centers j)‖ ^ (-(4 : ℝ)) := h1
            _ ≤ C_Phi * ((d_sep / 2) / Real.sqrt t) ^ (-(4 : ℝ)) :=
                mul_le_mul_of_nonneg_left hpow_le hCPhi_pos.le
            _ = C_Phi * (2 / d_sep) ^ 4 * t ^ 2 := by rw [hpow_eq]; ring
        have hbj_le : |(b j).1 - (b' j).1| ≤ 2 := by
          have hb1 := (b j).2
          have hb2 := (b' j).2
          rw [abs_le]
          constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
        have ht_exp : t ^ (c.lam - (1 / 2 : ℝ)) * t ^ 2 = t ^ (c.lam + (3 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]
          congr 1; norm_num; ring
        dsimp [XMode]
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)]
        calc |(b j).1 - (b' j).1| * t ^ (c.lam - (1 / 2 : ℝ)) *
              ‖c.Phi ((Real.sqrt t)⁻¹ • (y - cfg.centers j))‖
            ≤ 2 * t ^ (c.lam - (1 / 2 : ℝ)) * (C_Phi * (2 / d_sep) ^ 4 * t ^ 2) := by
              have hnn1 : 0 ≤ |(b j).1 - (b' j).1| * t ^ (c.lam - (1 / 2 : ℝ)) := by positivity
              have hnn2 : 0 ≤ C_Phi * (2 / d_sep) ^ 4 * t ^ 2 := by positivity
              calc |(b j).1 - (b' j).1| * t ^ (c.lam - (1 / 2 : ℝ)) *
                    ‖c.Phi ((Real.sqrt t)⁻¹ • (y - cfg.centers j))‖
                  ≤ |(b j).1 - (b' j).1| * t ^ (c.lam - (1 / 2 : ℝ)) * (C_Phi * (2 / d_sep) ^ 4 * t ^ 2) :=
                    mul_le_mul_of_nonneg_left hphi_bd hnn1
                _ ≤ (2 * t ^ (c.lam - (1 / 2 : ℝ))) * (C_Phi * (2 / d_sep) ^ 4 * t ^ 2) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hbj_le (Real.rpow_nonneg ht.le _)) hnn2
          _ = (2 * C_Phi * (2 / d_sep) ^ 4) * (t ^ (c.lam - (1 / 2 : ℝ)) * t ^ 2) := by ring
          _ = (2 * C_Phi * (2 / d_sep) ^ 4) * t ^ (c.lam + (3 / 2 : ℝ)) := by rw [ht_exp]
      have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Finset.card_erase_le.trans (by simp : (Finset.univ : Finset (Fin m)).card ≤ m))
      calc ‖remOther y‖
          ≤ ∑ j ∈ Finset.univ.erase i, ‖XMode c ((b j).1 - (b' j).1) t (y - cfg.centers j)‖ := hsum_le
        _ ≤ ∑ _j ∈ Finset.univ.erase i, (2 * C_Phi * (2 / d_sep) ^ 4) * t ^ (c.lam + (3 / 2 : ℝ)) :=
            Finset.sum_le_sum hterm_le
        _ = ((Finset.univ.erase i).card : ℝ) * ((2 * C_Phi * (2 / d_sep) ^ 4) * t ^ (c.lam + (3 / 2 : ℝ))) := by
            simp
        _ ≤ (m : ℝ) * ((2 * C_Phi * (2 / d_sep) ^ 4) * t ^ (c.lam + (3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = C_rem1 * t ^ (c.lam + (3 / 2 : ℝ)) := by dsimp [C_rem1]; ring
    -- Integrate `‖remOther y‖²` over `B`
    have hremOther_cont : Continuous remOther :=
      continuous_finsetSum _ fun j _ =>
        ((continuous_const_smul (((b j).1 - (b' j).1) * t ^ (c.lam - (1 / 2 : ℝ)))).comp
          (c.Phi_smooth.continuous.comp (continuous_const_smul (Real.sqrt t)⁻¹))).comp
          (continuous_id.sub continuous_const)
    have hint_remOther : IntegrableOn (fun y : Space3 => ‖remOther y‖ ^ 2) B volume :=
      ((hremOther_cont.norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (cfg.centers i) (R * Real.sqrt t))).mono_set Metric.ball_subset_closedBall
    have hremOther_int_le : ∫ y in B, ‖remOther y‖ ^ 2 ≤ C_other * t ^ (2 * a + (1 / 2 : ℝ)) := by
      have hconst_le : ∫ y in B, ‖remOther y‖ ^ 2 ≤
          ∫ _y in B, (C_rem1 * t ^ (c.lam + (3 / 2 : ℝ))) ^ 2 := by
        refine setIntegral_mono_on hint_remOther
          (integrableOn_const (hs := measure_ball_lt_top.ne))
          measurableSet_ball fun y hy => pow_le_pow_left₀ (norm_nonneg _) (hremOther_pw y hy) 2
      rw [setIntegral_const, smul_eq_mul, Measure.real,
        hvol_ball_eq (cfg.centers i) (mul_pos hR_pos hs_pos)] at hconst_le
      have hpow_comb : (R * Real.sqrt t) ^ 3 * V_ball * (C_rem1 * t ^ (c.lam + (3 / 2 : ℝ))) ^ 2 =
          C_other * t ^ (2 * c.lam + (9 / 2 : ℝ)) := by
        have ht1 : (Real.sqrt t) ^ 3 * (t ^ (c.lam + (3 / 2 : ℝ))) ^ 2 = t ^ (2 * c.lam + (9 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (t ^ ((1 : ℝ) / 2)) 3, ← Real.rpow_mul ht.le,
            ← Real.rpow_natCast (t ^ (c.lam + (3 / 2 : ℝ))) 2, ← Real.rpow_mul ht.le,
            ← Real.rpow_add ht]
          congr 1; ring
        calc (R * Real.sqrt t) ^ 3 * V_ball * (C_rem1 * t ^ (c.lam + (3 / 2 : ℝ))) ^ 2
            = (C_rem1 ^ 2 * (R ^ 3 * V_ball)) * ((Real.sqrt t) ^ 3 * (t ^ (c.lam + (3 / 2 : ℝ))) ^ 2) := by ring
          _ = C_other * t ^ (2 * c.lam + (9 / 2 : ℝ)) := by rw [ht1]
      rw [hpow_comb] at hconst_le
      have hexp_le : t ^ (2 * c.lam + (9 / 2 : ℝ)) ≤ t ^ (2 * a + (1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge ht ht_le_1 (by linarith [c.lam_bounds.1, ha2])
      exact hconst_le.trans (mul_le_mul_of_nonneg_left hexp_le hC_other_nn)
    -- Pointwise 4-term quadratic bound on `B`
    have hXi_eq : ∀ y : Space3,
        Xi y = ((u b t).1 y - (u b' t).1 y) +
          (multiApproxProfile c θ cfg b t y - (u b t).1 y) +
          ((u b' t).1 y - multiApproxProfile c θ cfg b' t y) +
          (-remOther y) := by
      intro y
      have hd := hdecomp y
      abel_nf at hd ⊢
      have h1 : multiApproxProfile c θ cfg b t y - multiApproxProfile c θ cfg b' t y - remOther y = Xi y := by
        rw [hdecomp y]; abel
      rw [← h1]; abel
    have hpw_4 : ∀ᵐ y ∂(volume.restrict B),
        ‖Xi y‖ ^ 2 ≤
          4 * ‖((u b t - u b' t).1 : Space3 → Space3) y‖ ^ 2 +
          4 * ‖(u b t).1 y - multiApproxProfile c θ cfg b t y‖ ^ 2 +
          4 * ‖(u b' t).1 y - multiApproxProfile c θ cfg b' t y‖ ^ 2 +
          4 * ‖remOther y‖ ^ 2 := by
      filter_upwards [ae_restrict_of_ae (s := B) (Lp.coeFn_sub (u b t).1 (u b' t).1)] with y hy
      have hsub_y : ((u b t - u b' t).1 : Space3 → Space3) y = (u b t).1 y - (u b' t).1 y := hy
      rw [hXi_eq y, hsub_y]
      have h4 := norm_sq_add4_le ((u b t).1 y - (u b' t).1 y)
        (multiApproxProfile c θ cfg b t y - (u b t).1 y)
        ((u b' t).1 y - multiApproxProfile c θ cfg b' t y)
        (-remOther y)
      simpa only [norm_sub_rev (multiApproxProfile c θ cfg b t y), norm_neg] using h4
    -- Exact integral of `‖Xi y‖²` on `B`
    have hXi_int : ∫ y in B, ‖Xi y‖ ^ 2 =
        |(b i).1 - (b' i).1| ^ 2 * IPhi * t ^ (2 * c.lam + (1 / 2 : ℝ)) := by
      have hcongr : ∀ y : Space3,
          ‖Xi y‖ ^ 2 = (|(b i).1 - (b' i).1| ^ 2 * (t ^ (c.lam - (1 / 2 : ℝ))) ^ 2) *
            ‖c.Phi ((Real.sqrt t)⁻¹ • (y - cfg.centers i))‖ ^ 2 := by
        intro y
        dsimp [Xi, XMode]
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)]
        ring
      simp_rw [hcongr, integral_const_mul]
      dsimp only [B]
      rw [setIntegral_ball_rescale_phi c.Phi (cfg.centers i) ht]
      have hpow : (t ^ (c.lam - (1 / 2 : ℝ))) ^ 2 * (Real.sqrt t) ^ 3 =
          t ^ (2 * c.lam + (1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast (t ^ (c.lam - (1 / 2 : ℝ))) 2, ← Real.rpow_mul ht.le,
          Real.sqrt_eq_rpow, ← Real.rpow_natCast (t ^ ((1 : ℝ) / 2)) 3, ← Real.rpow_mul ht.le,
          ← Real.rpow_add ht]
        congr 1; ring
      calc |(b i).1 - (b' i).1| ^ 2 * (t ^ (c.lam - (1 / 2 : ℝ))) ^ 2 * ((Real.sqrt t) ^ 3 * IPhi)
          = |(b i).1 - (b' i).1| ^ 2 * IPhi * ((t ^ (c.lam - (1 / 2 : ℝ))) ^ 2 * (Real.sqrt t) ^ 3) := by ring
        _ = |(b i).1 - (b' i).1| ^ 2 * IPhi * t ^ (2 * c.lam + (1 / 2 : ℝ)) := by rw [hpow]
    -- Integrability of all terms on `B`
    have hXi_cont : Continuous Xi :=
      ((continuous_const_smul (((b i).1 - (b' i).1) * t ^ (c.lam - (1 / 2 : ℝ)))).comp
        (c.Phi_smooth.continuous.comp (continuous_const_smul (Real.sqrt t)⁻¹))).comp
        (continuous_id.sub continuous_const)
    have hint_Xi : IntegrableOn (fun y : Space3 => ‖Xi y‖ ^ 2) B volume :=
      ((hXi_cont.norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (cfg.centers i) (R * Real.sqrt t))).mono_set Metric.ball_subset_closedBall
    have hint_diff : IntegrableOn (fun y : Space3 => ‖((u b t - u b' t).1 : Space3 → Space3) y‖ ^ 2) B volume :=
      (integrable_norm_sq_energySpace (u b t - u b' t)).integrableOn
    have hint_remb : IntegrableOn (fun y : Space3 => ‖(u b t).1 y - multiApproxProfile c θ cfg b t y‖ ^ 2) B volume :=
      integrableOn_norm_sq_sub_continuous (u b t) (continuous_multiApproxProfile c θ cfg b t)
        (cfg.centers i) (R * Real.sqrt t)
    have hint_remb' : IntegrableOn (fun y : Space3 => ‖(u b' t).1 y - multiApproxProfile c θ cfg b' t y‖ ^ 2) B volume :=
      integrableOn_norm_sq_sub_continuous (u b' t) (continuous_multiApproxProfile c θ cfg b' t)
        (cfg.centers i) (R * Real.sqrt t)
    have h12 : IntegrableOn (fun y : Space3 =>
        4 * ‖((u b t - u b' t).1 : Space3 → Space3) y‖ ^ 2 +
        4 * ‖(u b t).1 y - multiApproxProfile c θ cfg b t y‖ ^ 2) B volume :=
      (hint_diff.const_mul 4).add (hint_remb.const_mul 4)
    have h123 : IntegrableOn (fun y : Space3 =>
        4 * ‖((u b t - u b' t).1 : Space3 → Space3) y‖ ^ 2 +
        4 * ‖(u b t).1 y - multiApproxProfile c θ cfg b t y‖ ^ 2 +
        4 * ‖(u b' t).1 y - multiApproxProfile c θ cfg b' t y‖ ^ 2) B volume :=
      h12.add (hint_remb'.const_mul 4)
    have h1234 : IntegrableOn (fun y : Space3 =>
        4 * ‖((u b t - u b' t).1 : Space3 → Space3) y‖ ^ 2 +
        4 * ‖(u b t).1 y - multiApproxProfile c θ cfg b t y‖ ^ 2 +
        4 * ‖(u b' t).1 y - multiApproxProfile c θ cfg b' t y‖ ^ 2 +
        4 * ‖remOther y‖ ^ 2) B volume :=
      h123.add (hint_remOther.const_mul 4)
    have hmono := integral_mono_ae hint_Xi h1234 hpw_4
    rw [integral_add h123 (hint_remOther.const_mul 4),
        integral_add h12 (hint_remb'.const_mul 4),
        integral_add (hint_diff.const_mul 4) (hint_remb.const_mul 4),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        hXi_int] at hmono
    have hdiff_full : ∫ y in B, ‖((u b t - u b' t).1 : Space3 → Space3) y‖ ^ 2 ≤ ‖u b t - u b' t‖ ^ 2 := by
      calc ∫ y in B, ‖((u b t - u b' t).1 : Space3 → Space3) y‖ ^ 2
          ≤ ∫ y : Space3, ‖((u b t - u b' t).1 : Space3 → Space3) y‖ ^ 2 :=
            setIntegral_le_integral (integrable_norm_sq_energySpace (u b t - u b' t))
              (Eventually.of_forall fun _ => sq_nonneg _)
        _ = ‖u b t - u b' t‖ ^ 2 := integral_norm_sq_eq_norm_sq (u b t - u b' t).1
    have hrem_b := hrem b i R hR1 t ht ht_le_T0
    have hrem_b' := hrem b' i R hR1 t ht ht_le_T0
    have hsq_t : (t ^ (a + (1 : ℝ) / 4)) ^ 2 = t ^ (2 * a + (1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast (t ^ (a + (1 : ℝ) / 4)) 2, ← Real.rpow_mul ht.le]
      congr 1; ring
    have hcomb_rem :
        4 * (M * R ^ d * t ^ (a + (1 : ℝ) / 4)) ^ 2 +
        4 * (M * R ^ d * t ^ (a + (1 : ℝ) / 4)) ^ 2 +
        4 * (C_other * t ^ (2 * a + (1 / 2 : ℝ))) ≤
        C_err * t ^ (2 * a + (1 / 2 : ℝ)) := by
      have h1 : 4 * (M * R ^ d * t ^ (a + (1 : ℝ) / 4)) ^ 2 +
          4 * (M * R ^ d * t ^ (a + (1 : ℝ) / 4)) ^ 2 =
          8 * (M * R ^ d) ^ 2 * t ^ (2 * a + (1 / 2 : ℝ)) := by
        rw [mul_pow, hsq_t]; ring
      rw [h1]
      have htp : 0 ≤ t ^ (2 * a + (1 / 2 : ℝ)) := Real.rpow_nonneg ht.le _
      dsimp [C_err]
      nlinarith
    linarith
  -- Choose `c_T > 0` independent of `b, b'` handling all `Δ ∈ (0, 2]`
  have hgap : 0 < a - c.lam := sub_pos.mpr ha1
  have hden : 0 < a + (3 : ℝ) / 4 := by linarith [c.lam_bounds.1]
  let α : ℝ := (a - c.lam) / (a + (3 : ℝ) / 4)
  have hα_pos : 0 < α := div_pos hgap hden
  let c_T1 : ℝ := (IPhi / (2 * C_err)) ^ (1 / (2 * (a - c.lam)))
  let c_T2 : ℝ := min (T / 2) T1 / ((2 : ℝ) ^ (1 / (a - c.lam)))
  let c_T : ℝ := min c_T1 c_T2
  have hcT_pos : 0 < c_T := lt_min (Real.rpow_pos_of_pos (by positivity) _)
    (div_pos (lt_min (half_pos hT) hT1_pos) (Real.rpow_pos_of_pos (by norm_num) _))
  have hcT_err : C_err * c_T ^ (2 * (a - c.lam)) ≤ IPhi / 2 := by
    have hle : c_T ^ (2 * (a - c.lam)) ≤ c_T1 ^ (2 * (a - c.lam)) :=
      Real.rpow_le_rpow hcT_pos.le (min_le_left _ _) (by linarith)
    have heq : c_T1 ^ (2 * (a - c.lam)) = IPhi / (2 * C_err) := by
      dsimp [c_T1]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : 2 * (a - c.lam) ≠ 0),
        Real.rpow_one]
    calc C_err * c_T ^ (2 * (a - c.lam))
        ≤ C_err * c_T1 ^ (2 * (a - c.lam)) := mul_le_mul_of_nonneg_left hle hC_err_pos.le
      _ = C_err * (IPhi / (2 * C_err)) := by rw [heq]
      _ = IPhi / 2 := by field_simp [hC_err_pos.ne']
  have hcT_time : c_T * (2 : ℝ) ^ (1 / (a - c.lam)) ≤ min (T / 2) T1 := by
    calc c_T * (2 : ℝ) ^ (1 / (a - c.lam))
        ≤ c_T2 * (2 : ℝ) ^ (1 / (a - c.lam)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (by norm_num) _)
      _ = min (T / 2) T1 := by
          dsimp [c_T2]
          exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by norm_num) _).ne'
  -- Compute quantitative separation constant `√c_low` and reverse Holder constant `K_T`
  let c_low : ℝ := (IPhi / 8) * (c_T / 2) ^ (2 * c.lam + (3 / 2 : ℝ))
  have hc_low_pos : 0 < c_low := mul_pos (by positivity) (Real.rpow_pos_of_pos (half_pos hcT_pos) _)
  let K_T : ℝ := (c_low⁻¹) ^ (α / 2)
  have hKT_pos : 0 < K_T := Real.rpow_pos_of_pos (inv_pos.mpr hc_low_pos) _
  -- First prove the quantitative squared separation `c_low * Δ ^ (2 / α) ≤ dist (U b) (U b') ^ 2`
  have hquant_sq : ∀ b b' : Fin m → Set.Icc (-1 : ℝ) 1,
      c_low * (dist (fun i : Fin m => (b i).1) (fun i : Fin m => (b' i).1)) ^ (2 / α) ≤
        dist (U b) (U b') ^ 2 := by
    intro b b'
    let Δ : ℝ := dist (fun i : Fin m => (b i).1) (fun i : Fin m => (b' i).1)
    change c_low * Δ ^ (2 / α) ≤ dist (U b) (U b') ^ 2
    by_cases hΔ0 : Δ = 0
    · rw [hΔ0, Real.zero_rpow (by positivity : 2 / α ≠ 0), mul_zero]
      exact sq_nonneg _
    · have hΔ_pos : 0 < Δ := lt_of_le_of_ne dist_nonneg (Ne.symm hΔ0)
      have hΔ_le2 : Δ ≤ 2 := by
        rw [dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 2)]
        intro i
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [(b i).2.1, (b i).2.2, (b' i).2.1, (b' i).2.2]
      have hm_pos : 0 < m := hm
      have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
      obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i : Fin m => dist (b i).1 (b' i).1)
      have hΔ_eq : |(b i_max).1 - (b' i_max).1| = Δ := by
        rw [← Real.dist_eq]
        have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m => dist (b i).1 (b' i).1) :=
          Finset.le_sup'_of_le (fun i : Fin m => dist (b i).1 (b' i).1)
            (Finset.mem_univ (⟨0, hm_pos⟩ : Fin m)) dist_nonneg
        have hsup : Δ = Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m => dist (b i).1 (b' i).1) := by
          apply le_antisymm
          · change dist (fun i : Fin m => (b i).1) (fun i : Fin m => (b' i).1) ≤ _
            rw [dist_pi_le_iff hsup_nn]
            intro i
            exact Finset.le_sup' (fun j : Fin m => dist (b j).1 (b' j).1) (Finset.mem_univ i)
          · exact Finset.sup'_le _ _ fun i _ =>
              dist_le_pi_dist (fun j : Fin m => (b j).1) (fun j : Fin m => (b' j).1) i
        linarith
      let t_star : ℝ := c_T * Δ ^ (1 / (a - c.lam))
      have ht_star_pos : 0 < t_star := mul_pos hcT_pos (Real.rpow_pos_of_pos hΔ_pos _)
      have ht_star_le : t_star ≤ min (T / 2) T1 := by
        have hpow : Δ ^ (1 / (a - c.lam)) ≤ (2 : ℝ) ^ (1 / (a - c.lam)) :=
          Real.rpow_le_rpow hΔ_pos.le hΔ_le2 (by positivity)
        exact (mul_le_mul_of_nonneg_left hpow hcT_pos.le).trans hcT_time
      have hIcc_sub : Set.Icc (t_star / 2) t_star ⊆ Set.Ioo (0 : ℝ) T := by
        intro t ht
        refine ⟨lt_of_lt_of_le (half_pos ht_star_pos) ht.1, ?_⟩
        have h1 : t_star ≤ T / 2 := ht_star_le.trans (min_le_left _ _)
        linarith [ht.2, hT]
      have hlb_Icc : ∀ t ∈ Set.Icc (t_star / 2) t_star,
          (IPhi / 8) * Δ ^ 2 * (t_star / 2) ^ (2 * c.lam + (1 / 2 : ℝ)) ≤ ‖u b t - u b' t‖ ^ 2 := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le (half_pos ht_star_pos) ht.1
        have ht_le_T1 : t ≤ T1 := ht.2.trans (ht_star_le.trans (min_le_right _ _))
        have hbase := htime_lb b b' i_max ht_pos ht_le_T1
        rw [hΔ_eq] at hbase
        have ht_gap : t ^ (2 * (a - c.lam)) ≤ c_T ^ (2 * (a - c.lam)) * Δ ^ 2 := by
          calc t ^ (2 * (a - c.lam))
              ≤ t_star ^ (2 * (a - c.lam)) := Real.rpow_le_rpow ht_pos.le ht.2 (by linarith)
            _ = c_T ^ (2 * (a - c.lam)) * (Δ ^ (1 / (a - c.lam))) ^ (2 * (a - c.lam)) :=
                Real.mul_rpow hcT_pos.le (Real.rpow_nonneg hΔ_pos.le _)
            _ = c_T ^ (2 * (a - c.lam)) * Δ ^ 2 := by
                rw [← Real.rpow_mul hΔ_pos.le]
                have hexp : 1 / (a - c.lam) * (2 * (a - c.lam)) = (2 : ℕ) := by
                  field_simp [hgap.ne']; norm_num
                rw [hexp, Real.rpow_natCast]
        have herr_le : C_err * t ^ (2 * a + (1 / 2 : ℝ)) ≤
            (IPhi / 2) * Δ ^ 2 * t ^ (2 * c.lam + (1 / 2 : ℝ)) := by
          have hsplit : t ^ (2 * a + (1 / 2 : ℝ)) = t ^ (2 * (a - c.lam)) * t ^ (2 * c.lam + (1 / 2 : ℝ)) := by
            rw [← Real.rpow_add ht_pos]; congr 1; ring
          rw [hsplit]
          calc C_err * (t ^ (2 * (a - c.lam)) * t ^ (2 * c.lam + (1 / 2 : ℝ)))
              ≤ C_err * ((c_T ^ (2 * (a - c.lam)) * Δ ^ 2) * t ^ (2 * c.lam + (1 / 2 : ℝ))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right ht_gap (Real.rpow_nonneg ht_pos.le _)) hC_err_pos.le
            _ = (C_err * c_T ^ (2 * (a - c.lam))) * (Δ ^ 2 * t ^ (2 * c.lam + (1 / 2 : ℝ))) := by ring
            _ ≤ (IPhi / 2) * (Δ ^ 2 * t ^ (2 * c.lam + (1 / 2 : ℝ))) :=
                mul_le_mul_of_nonneg_right hcT_err (by positivity)
            _ = (IPhi / 2) * Δ ^ 2 * t ^ (2 * c.lam + (1 / 2 : ℝ)) := by ring
        have ht_mono : (t_star / 2) ^ (2 * c.lam + (1 / 2 : ℝ)) ≤ t ^ (2 * c.lam + (1 / 2 : ℝ)) :=
          Real.rpow_le_rpow (half_pos ht_star_pos).le ht.1 (by linarith [c.lam_bounds.1])
        have h4le : (IPhi / 2) * Δ ^ 2 * (t_star / 2) ^ (2 * c.lam + (1 / 2 : ℝ)) ≤
            4 * ‖u b t - u b' t‖ ^ 2 := by
          calc (IPhi / 2) * Δ ^ 2 * (t_star / 2) ^ (2 * c.lam + (1 / 2 : ℝ))
              ≤ (IPhi / 2) * Δ ^ 2 * t ^ (2 * c.lam + (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left ht_mono (by positivity)
            _ ≤ Δ ^ 2 * IPhi * t ^ (2 * c.lam + (1 / 2 : ℝ)) - C_err * t ^ (2 * a + (1 / 2 : ℝ)) := by
                linarith
            _ ≤ 4 * ‖u b t - u b' t‖ ^ 2 := hbase
        linarith
      have hdist_sq := spaceTimeL2_dist_sq_ge_of_Icc (by linarith : t_star / 2 ≤ t_star)
        hIcc_sub (by positivity) (hU_sec b) (hU_sec b') hlb_Icc
      have hlhs_eq : (t_star - t_star / 2) * ((IPhi / 8) * Δ ^ 2 * (t_star / 2) ^ (2 * c.lam + (1 / 2 : ℝ))) =
          c_low * Δ ^ (2 / α) := by
        have hlen : t_star - t_star / 2 = t_star / 2 := by ring
        rw [hlen]
        have hprod : (t_star / 2) * (t_star / 2) ^ (2 * c.lam + (1 / 2 : ℝ)) =
            (t_star / 2) ^ (2 * c.lam + (3 / 2 : ℝ)) := by
          calc (t_star / 2) * (t_star / 2) ^ (2 * c.lam + (1 / 2 : ℝ))
              = (t_star / 2) ^ (1 : ℝ) * (t_star / 2) ^ (2 * c.lam + (1 / 2 : ℝ)) := by
                rw [Real.rpow_one]
            _ = (t_star / 2) ^ (1 + (2 * c.lam + (1 / 2 : ℝ))) :=
                (Real.rpow_add (half_pos ht_star_pos) 1 _).symm
            _ = (t_star / 2) ^ (2 * c.lam + (3 / 2 : ℝ)) := by congr 1; ring
        have ht_split : t_star / 2 = (c_T / 2) * Δ ^ (1 / (a - c.lam)) := by
          dsimp [t_star]; ring
        have hpow_split : (t_star / 2) ^ (2 * c.lam + (3 / 2 : ℝ)) =
            (c_T / 2) ^ (2 * c.lam + (3 / 2 : ℝ)) *
              Δ ^ ((2 * c.lam + (3 / 2 : ℝ)) / (a - c.lam)) := by
          rw [ht_split, Real.mul_rpow (half_pos hcT_pos).le (Real.rpow_nonneg hΔ_pos.le _),
            ← Real.rpow_mul hΔ_pos.le]
          congr 2; ring
        have hΔ_exp : Δ ^ 2 * Δ ^ ((2 * c.lam + (3 / 2 : ℝ)) / (a - c.lam)) = Δ ^ (2 / α) := by
          rw [← Real.rpow_natCast Δ 2, ← Real.rpow_add hΔ_pos]
          congr 1
          dsimp [α]
          field_simp [hgap.ne', hden.ne']
          ring
        calc (t_star / 2) * ((IPhi / 8) * Δ ^ 2 * (t_star / 2) ^ (2 * c.lam + (1 / 2 : ℝ)))
            = (IPhi / 8) * Δ ^ 2 * ((t_star / 2) * (t_star / 2) ^ (2 * c.lam + (1 / 2 : ℝ))) := by ring
          _ = (IPhi / 8) * Δ ^ 2 * (t_star / 2) ^ (2 * c.lam + (3 / 2 : ℝ)) := by rw [hprod]
          _ = ((IPhi / 8) * (c_T / 2) ^ (2 * c.lam + (3 / 2 : ℝ))) *
                (Δ ^ 2 * Δ ^ ((2 * c.lam + (3 / 2 : ℝ)) / (a - c.lam))) := by rw [hpow_split]; ring
          _ = c_low * Δ ^ (2 / α) := by rw [hΔ_exp]
      rwa [hlhs_eq] at hdist_sq
  refine ⟨⟨U, Real.sqrt c_low, Real.sqrt_pos.mpr hc_low_pos, hU_mem, fun b b' => ?_⟩, ?_⟩
  · let Δ : ℝ := dist (fun i : Fin m => (b i).1) (fun i : Fin m => (b' i).1)
    change Real.sqrt c_low * Δ ^ ((a + (3 : ℝ) / 4) / (a - c.lam)) ≤ ‖U b - U b'‖
    have hsq : c_low * Δ ^ (2 / α) ≤ ‖U b - U b'‖ ^ 2 := by
      rw [← dist_eq_norm]
      exact hquant_sq b b'
    have hexp_eq : (a + (3 : ℝ) / 4) / (a - c.lam) = 1 / α := by
      dsimp [α]; field_simp [hgap.ne', hden.ne']
    have hsq_lhs : (Real.sqrt c_low * Δ ^ ((a + (3 : ℝ) / 4) / (a - c.lam))) ^ 2 = c_low * Δ ^ (2 / α) := by
      rw [mul_pow, Real.sq_sqrt hc_low_pos.le, hexp_eq, ← Real.rpow_natCast (Δ ^ (1 / α)) 2,
        ← Real.rpow_mul dist_nonneg]
      congr 2; ring
    have hnn1 : 0 ≤ Real.sqrt c_low * Δ ^ ((a + (3 : ℝ) / 4) / (a - c.lam)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg dist_nonneg _)
    have hnn2 : 0 ≤ ‖U b - U b'‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖U b - U b'‖ - Real.sqrt c_low * Δ ^ ((a + (3 : ℝ) / 4) / (a - c.lam)))]
  · refine dimH_ge_of_holder_lower_bound hα_pos hKT_pos U hU_mem fun b b' => ?_
    let Δ : ℝ := dist (fun i : Fin m => (b i).1) (fun i : Fin m => (b' i).1)
    change Δ ≤ K_T * dist (U b) (U b') ^ α
    by_cases hΔ0 : Δ = 0
    · rw [hΔ0]
      exact mul_nonneg hKT_pos.le (Real.rpow_nonneg dist_nonneg _)
    · have hΔ_pos : 0 < Δ := lt_of_le_of_ne dist_nonneg (Ne.symm hΔ0)
      have hdist_sq : c_low * Δ ^ (2 / α) ≤ dist (U b) (U b') ^ 2 := hquant_sq b b'
      have hdiv : Δ ^ (2 / α) ≤ c_low⁻¹ * dist (U b) (U b') ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hdist_sq (inv_nonneg.mpr hc_low_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc_low_pos.ne', one_mul] at h
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hΔ_pos.le _) hdiv (by positivity : (0 : ℝ) ≤ α / 2)
      have hleft : (Δ ^ (2 / α)) ^ (α / 2) = Δ := by
        rw [← Real.rpow_mul hΔ_pos.le]
        have hexp : 2 / α * (α / 2) = 1 := by field_simp [hα_pos.ne']
        rw [hexp, Real.rpow_one]
      have hright : (c_low⁻¹ * dist (U b) (U b') ^ 2) ^ (α / 2) = K_T * dist (U b) (U b') ^ α := by
        rw [Real.mul_rpow (inv_nonneg.mpr hc_low_pos.le) (sq_nonneg _),
          ← Real.rpow_natCast (dist (U b) (U b')) 2, ← Real.rpow_mul dist_nonneg, Nat.cast_ofNat]
        have hexp : (2 : ℝ) * (α / 2) = α := by ring
        rw [hexp]
      rwa [hleft, hright] at hrpow

/-! ### Part 4: Dilation of a Fixed Cutoff Field, Countable Disjoint Sum `Ψ`, and `Corollary 7.1` -/

lemma memLp_dilateL2 {lam : ℝ} (hlam : 0 < lam) (u : L2Field) :
    MemLp (fun y : Space3 => lam⁻¹ • (u : Space3 → Space3) (lam⁻¹ • y)) 2 volume := by
  have hcomp : MemLp (fun y : Space3 => (u : Space3 → Space3) (lam⁻¹ • y)) 2 volume := by
    have hu := Lp.memLp u
    have hmeas : AEStronglyMeasurable (fun y : Space3 => (u : Space3 → Space3) (lam⁻¹ • y)) volume :=
      hu.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hlam.ne'))
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    · simp only [ENNReal.toReal_ofNat]
      have hchg : ∫⁻ y : Space3, ‖(u : Space3 → Space3) (lam⁻¹ • y)‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (lam ^ 3) * ∫⁻ z : Space3, ‖(u : Space3 → Space3) z‖ₑ ^ (2 : ℝ) := by
        simp_rw [enorm_rpow_two_eq_ofReal]
        have hu_sq : Integrable (fun z : Space3 => ‖(u : Space3 → Space3) z‖ ^ 2) volume :=
          hu.norm.integrable_sq
        have hcomp_sq : Integrable (fun y : Space3 => ‖(u : Space3 → Space3) (lam⁻¹ • y)‖ ^ 2) volume :=
          hu_sq.comp_smul (inv_ne_zero hlam.ne')
        rw [← ofReal_integral_eq_lintegral_ofReal hcomp_sq (Eventually.of_forall fun _ => sq_nonneg _),
          ← ofReal_integral_eq_lintegral_ofReal hu_sq (Eventually.of_forall fun _ => sq_nonneg _),
          Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Space3))
            (f := fun z : Space3 => ‖(u : Space3 → Space3) z‖ ^ 2)
            (hR := inv_nonneg.mpr hlam.le)]
        have hfin : Module.finrank ℝ Space3 = 3 := by simp [Space3]
        rw [hfin, smul_eq_mul, inv_pow, inv_inv, ENNReal.ofReal_mul (by positivity)]
      rw [hchg]
      have hu_lt : ∫⁻ z : Space3, ‖(u : Space3 → Space3) z‖ₑ ^ (2 : ℝ) < ⊤ := by
        have h := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := 2) (by norm_num)
          (by norm_num) hu.aestronglyMeasurable).mp hu.eLpNorm_lt_top
        simpa only [ENNReal.toReal_ofNat] using h
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_lt
    · exact hmeas
  exact hcomp.const_smul lam⁻¹

/-- Rescaling dilation `y ↦ λ⁻¹ • u(λ⁻¹ • y)` on `L²(ℝ³; ℝ³)` for `λ > 0`. -/
noncomputable def dilateL2 (lam : ℝ) (hlam : 0 < lam) (u : L2Field) : L2Field :=
  (memLp_dilateL2 hlam u).toLp (fun y : Space3 => lam⁻¹ • (u : Space3 → Space3) (lam⁻¹ • y))

lemma dilateL2_ae {lam : ℝ} (hlam : 0 < lam) (u : L2Field) :
    (dilateL2 lam hlam u : Space3 → Space3) =ᵐ[volume]
      fun y : Space3 => lam⁻¹ • (u : Space3 → Space3) (lam⁻¹ • y) :=
  (memLp_dilateL2 hlam u).coeFn_toLp

/-- Exact `L²` dilation norm: `‖dilateL2 λ u‖ = √λ * ‖u‖`. -/
lemma norm_dilateL2 {lam : ℝ} (hlam : 0 < lam) (u : L2Field) :
    ‖dilateL2 lam hlam u‖ = Real.sqrt lam * ‖u‖ := by
  have hsq : ‖dilateL2 lam hlam u‖ ^ 2 = (Real.sqrt lam * ‖u‖) ^ 2 := by
    rw [← integral_norm_sq_eq_norm_sq]
    have hcongr : (fun y : Space3 => ‖(dilateL2 lam hlam u : Space3 → Space3) y‖ ^ 2) =ᵐ[volume]
        fun y : Space3 => (lam⁻¹) ^ 2 * ‖(u : Space3 → Space3) (lam⁻¹ • y)‖ ^ 2 := by
      filter_upwards [dilateL2_ae hlam u] with y hy
      rw [hy, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), mul_pow]
    rw [integral_congr_ae hcongr, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Space3))
        (f := fun z : Space3 => ‖(u : Space3 → Space3) z‖ ^ 2)
        (hR := inv_nonneg.mpr hlam.le)]
    have hfin : Module.finrank ℝ Space3 = 3 := by simp [Space3]
    rw [hfin, smul_eq_mul, integral_norm_sq_eq_norm_sq, mul_pow, Real.sq_sqrt hlam.le]
    field_simp [hlam.ne']
  have h1 : 0 ≤ ‖dilateL2 lam hlam u‖ := norm_nonneg _
  have h2 : 0 ≤ Real.sqrt lam * ‖u‖ := by positivity
  nlinarith

/-- Dilation preserves the weak divergence-free property. -/
lemma isWeaklyDivFree_dilateL2 {lam : ℝ} (hlam : 0 < lam) {u : L2Field} (hu : IsWeaklyDivFree u) :
    IsWeaklyDivFree (dilateL2 lam hlam u) := by
  intro φ hφ
  have h1 : (fun y : Space3 => inner ℝ ((dilateL2 lam hlam u : Space3 → Space3) y) (gradScalar φ y)) =ᵐ[volume]
      fun y : Space3 => lam⁻¹ * inner ℝ ((u : Space3 → Space3) (lam⁻¹ • y)) (gradScalar φ y) := by
    filter_upwards [dilateL2_ae hlam u] with y hy
    rw [hy, real_inner_smul_left]
  rw [integral_congr_ae h1, integral_const_mul]
  let ψ : Space3 → ℝ := fun z => φ (lam • z)
  have hψ_smooth : ContDiff ℝ ∞ ψ := hφ.1.comp (contDiff_const_smul lam)
  have hψ_supp : HasCompactSupport ψ := by
    let e : Space3 ≃ₜ Space3 := Homeomorph.smul (Units.mk0 lam hlam.ne')
    exact hφ.2.comp_homeomorph e
  have hgrad : ∀ z : Space3, gradScalar ψ z = lam • gradScalar φ (lam • z) := by
    intro z
    ext i
    have h1 : HasFDerivAt φ (fderiv ℝ φ (lam • z)) (lam • z) :=
      (hφ.1.differentiable (by simp) (lam • z)).hasFDerivAt
    have h2 : HasFDerivAt (fun w : Space3 => lam • w) (lam • ContinuousLinearMap.id ℝ Space3) z :=
      (hasFDerivAt_id z).const_smul lam
    have hcomp := h1.comp z h2
    change fderiv ℝ (φ ∘ fun w => lam • w) z (basis3 i) = lam * fderiv ℝ φ (lam • z) (basis3 i)
    rw [hcomp.fderiv]
    simp
  have hchg : ∫ y : Space3, inner ℝ ((u : Space3 → Space3) (lam⁻¹ • y)) (gradScalar φ y) =
      lam ^ 2 * ∫ z : Space3, inner ℝ ((u : Space3 → Space3) z) (gradScalar ψ z) := by
    have hrew : (fun y : Space3 => inner ℝ ((u : Space3 → Space3) (lam⁻¹ • y)) (gradScalar φ y)) =
        fun y : Space3 => inner ℝ ((u : Space3 → Space3) (lam⁻¹ • y)) (gradScalar φ (lam • (lam⁻¹ • y))) := by
      funext y; rw [smul_inv_smul₀ hlam.ne']
    rw [hrew, Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Space3))
      (f := fun z : Space3 => inner ℝ ((u : Space3 → Space3) z) (gradScalar φ (lam • z)))
      (hR := inv_nonneg.mpr hlam.le)]
    have hfin : Module.finrank ℝ Space3 = 3 := by simp [Space3]
    rw [hfin, smul_eq_mul, inv_pow, inv_inv]
    have hgrad_inner : ∀ z : Space3,
        inner ℝ ((u : Space3 → Space3) z) (gradScalar ψ z) =
          lam * inner ℝ ((u : Space3 → Space3) z) (gradScalar φ (lam • z)) := fun z => by
      rw [hgrad z, real_inner_smul_right]
    simp_rw [hgrad_inner, integral_const_mul]
    ring
  rw [hchg, hu ψ ⟨hψ_smooth, hψ_supp⟩]
  ring

/-- Dilation acting on `H = EnergySpace`. -/
noncomputable def dilateH (lam : ℝ) (hlam : 0 < lam) (ψ : EnergySpace) : EnergySpace :=
  ⟨dilateL2 lam hlam ψ.1, isWeaklyDivFree_dilateL2 hlam ψ.2⟩

lemma norm_dilateH {lam : ℝ} (hlam : 0 < lam) (ψ : EnergySpace) :
    ‖dilateH lam hlam ψ‖ = Real.sqrt lam * ‖ψ‖ :=
  norm_dilateL2 hlam ψ.1

/-- Dilation covariance of `localizedField c.U0 (θ.dilate ρ)` for positive scales `ρ, λ > 0`
and nonzero `y ≠ 0` (scaling identity holds pointwise off the origin). -/
lemma localizedField_dilate_eq (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam) (y : Space3) (hy : y ≠ 0) :
    localizedField c.U0 (θ.dilate (lam * ρ)) y =
      lam⁻¹ • localizedField c.U0 (θ.dilate ρ) (lam⁻¹ • y) := by
  have hy' : lam⁻¹ • y ≠ 0 := smul_ne_zero (inv_ne_zero hlam.ne') hy
  have hU0_eq : c.U0 y = lam⁻¹ • c.U0 (lam⁻¹ • y) := by
    have h := c.U0_homog_neg_one lam⁻¹ (inv_pos.mpr hlam) y hy
    rw [h, inv_inv, inv_smul_smul₀ hlam.ne']
  -- Potential invariance: `F_{λρ}(z) = F_ρ(λ⁻¹ • z)` everywhere
  let F1 : Space3 → Space3 := fun z => θ.dilate ρ z • cross3 (c.U0 z) z
  let F2 : Space3 → Space3 := fun z => θ.dilate (lam * ρ) z • cross3 (c.U0 z) z
  have hF_eq : ∀ z : Space3, F2 z = F1 (lam⁻¹ • z) := by
    intro z
    by_cases hz : z = 0
    · subst hz
      have h1 : θ.dilate (lam * ρ) 0 = 0 := by
        simpa [SmoothRadialCutoff.dilate] using θ.zero_inner 0 (by norm_num)
      have h2 : θ.dilate ρ 0 = 0 := by
        simpa [SmoothRadialCutoff.dilate] using θ.zero_inner 0 (by norm_num)
      simp [F1, F2, h1, h2]
    · have hθ : θ.dilate (lam * ρ) z = θ.dilate ρ (lam⁻¹ • z) := by
        simp only [SmoothRadialCutoff.dilate, mul_inv_rev, smul_smul]
      have hcross : cross3 (c.U0 z) z = cross3 (c.U0 (lam⁻¹ • z)) (lam⁻¹ • z) := by
        have hu := c.U0_homog_neg_one lam⁻¹ (inv_pos.mpr hlam) z hz
        rw [hu, inv_inv]
        ext i
        fin_cases i <;> (dsimp [cross3]; field_simp [hlam.ne'])
      simp [F1, F2, hθ, hcross]
  have hF1_cd : ContDiff ℝ ∞ F1 := contDiff_cutoff_potential c θ hρ
  have hpart : ∀ i j : Fin 3,
      partialDerivScalar i (fun z => F2 z j) y =
        lam⁻¹ * partialDerivScalar i (fun z => F1 z j) (lam⁻¹ • y) := by
    intro i j
    have hfeq : (fun z => F2 z j) = fun z => F1 (lam⁻¹ • z) j := funext fun z => by rw [hF_eq z]
    rw [hfeq]
    let f1j : Space3 → ℝ := fun z => F1 z j
    have hf1j_cd : ContDiff ℝ ∞ f1j :=
      ((ContinuousLinearMap.proj j).comp (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).contDiff.comp hF1_cd
    have h1 : HasFDerivAt f1j (fderiv ℝ f1j (lam⁻¹ • y)) (lam⁻¹ • y) :=
      (hf1j_cd.differentiable (by simp) (lam⁻¹ • y)).hasFDerivAt
    have h2 : HasFDerivAt (fun z : Space3 => lam⁻¹ • z) (lam⁻¹ • ContinuousLinearMap.id ℝ Space3) y :=
      (hasFDerivAt_id y).const_smul lam⁻¹
    have hcomp := h1.comp y h2
    change fderiv ℝ (f1j ∘ fun z => lam⁻¹ • z) y (basis3 i) = lam⁻¹ * fderiv ℝ f1j (lam⁻¹ • y) (basis3 i)
    rw [hcomp.fderiv]
    simp
  have hW_eq : cutoffTail c.U0 (θ.dilate (lam * ρ)) y =
      lam⁻¹ • cutoffTail c.U0 (θ.dilate ρ) (lam⁻¹ • y) := by
    ext i
    fin_cases i
    · change partialDerivScalar 1 (fun z => F2 z 2) y - partialDerivScalar 2 (fun z => F2 z 1) y =
          lam⁻¹ * (partialDerivScalar 1 (fun z => F1 z 2) (lam⁻¹ • y) -
            partialDerivScalar 2 (fun z => F1 z 1) (lam⁻¹ • y))
      rw [hpart 1 2, hpart 2 1]; ring
    · change partialDerivScalar 2 (fun z => F2 z 0) y - partialDerivScalar 0 (fun z => F2 z 2) y =
          lam⁻¹ * (partialDerivScalar 2 (fun z => F1 z 0) (lam⁻¹ • y) -
            partialDerivScalar 0 (fun z => F1 z 2) (lam⁻¹ • y))
      rw [hpart 2 0, hpart 0 2]; ring
    · change partialDerivScalar 0 (fun z => F2 z 1) y - partialDerivScalar 1 (fun z => F2 z 0) y =
          lam⁻¹ * (partialDerivScalar 0 (fun z => F1 z 1) (lam⁻¹ • y) -
            partialDerivScalar 1 (fun z => F1 z 0) (lam⁻¹ • y))
      rw [hpart 0 1, hpart 1 0]; ring
  simp only [localizedField, hU0_eq, hW_eq, smul_sub]

/-- If `w ∈ H` vanishes a.e. on `Metric.ball x δ` (`δ > 0`), adding `w` to `g` preserves `CenteredBound g x`. -/
lemma centeredBound_add_of_vanish_near {g w : EnergySpace} {x : Space3} {δ : ℝ}
    (hδ : 0 < δ) (hg : CenteredBound g x)
    (hw : ∀ᵐ y : Space3, y ∈ Metric.ball x δ → (w.1 : Space3 → Space3) y = 0) :
    CenteredBound (g + w) x := by
  rcases hg with ⟨C, hC⟩
  let C2 : ℝ := δ ^ (-(3 : ℝ)) * ‖g + w‖ ^ 2
  refine ⟨max C C2, fun r hr_pos hr_le1 => ?_⟩
  by_cases hsmall : r ≤ δ
  · have hcongr : ∀ᵐ y ∂(volume.restrict (Metric.ball x r)),
        ‖((g + w).1 : Space3 → Space3) y‖ ^ 2 = ‖(g.1 : Space3 → Space3) y‖ ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (s := Metric.ball x r) (Lp.coeFn_add g.1 w.1),
        ae_restrict_of_ae (s := Metric.ball x r) hw] with y hy hadd hw0
      have hyδ : y ∈ Metric.ball x δ := Metric.ball_subset_ball hsmall hy
      have h1 : ((g + w).1 : Space3 → Space3) y = (g.1 : Space3 → Space3) y + (w.1 : Space3 → Space3) y := hadd
      rw [h1, hw0 hyδ, add_zero]
    rw [integral_congr_ae hcongr]
    exact (hC r hr_pos hr_le1).trans (le_max_left _ _)
  · push Not at hsmall
    have hrpow : r ^ (-(3 : ℝ)) ≤ δ ^ (-(3 : ℝ)) := by
      rw [Real.rpow_neg hr_pos.le, Real.rpow_neg hδ.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hδ 3) (Real.rpow_le_rpow hδ.le hsmall.le (by norm_num))
    have hint : ∫ y in Metric.ball x r, ‖((g + w).1 : Space3 → Space3) y‖ ^ 2 ≤ ‖g + w‖ ^ 2 := by
      calc ∫ y in Metric.ball x r, ‖((g + w).1 : Space3 → Space3) y‖ ^ 2
          ≤ ∫ y : Space3, ‖((g + w).1 : Space3 → Space3) y‖ ^ 2 :=
            setIntegral_le_integral (integrable_norm_sq_energySpace (g + w))
              (Eventually.of_forall fun _ => sq_nonneg _)
        _ = ‖g + w‖ ^ 2 := integral_norm_sq_eq_norm_sq (g + w).1
    have hstep : r ^ (-(3 : ℝ)) * ∫ y in Metric.ball x r, ‖((g + w).1 : Space3 → Space3) y‖ ^ 2 ≤ C2 :=
      (mul_le_mul_of_nonneg_left hint (Real.rpow_nonneg hr_pos.le _)).trans
        (mul_le_mul_of_nonneg_right hrpow (sq_nonneg _))
    exact hstep.trans (le_max_right _ _)

/-- If a summable series `∑' i, f i` in `H` has every term vanishing a.e. on a measurable set `A`,
then the infinite sum `∑' i, f i` also vanishes a.e. on `A`. -/
lemma tsum_vanish_ae_on {f : ℕ → EnergySpace} (hf : Summable f) {A : Set Space3}
    (hA : MeasurableSet A)
    (hvan : ∀ i : ℕ, ∀ᵐ y : Space3, y ∈ A → ((f i).1 : Space3 → Space3) y = 0) :
    ∀ᵐ y : Space3, y ∈ A → (((∑' i, f i : EnergySpace).1 : Space3 → Space3) y) = 0 := by
  let S : EnergySpace := ∑' i, f i
  have hpart_lim : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, f i) atTop (𝓝 S) :=
    hf.hasSum.tendsto_sum_nat
  have hpart_van : ∀ N : ℕ, ∀ᵐ y : Space3, y ∈ A →
      (((∑ i ∈ Finset.range N, f i : EnergySpace).1 : Space3 → Space3) y) = 0 := by
    intro N
    have hcoe : (∑ i ∈ Finset.range N, f i).1 = ∑ i ∈ Finset.range N, (f i).1 := by simp
    rw [hcoe]
    have h1 := lp_coeFn_finset_sum (Finset.range N) (fun i => (f i).1)
    have h2 : ∀ᵐ y : Space3, ∀ i : ℕ, y ∈ A → ((f i).1 : Space3 → Space3) y = 0 :=
      ae_all_iff.mpr hvan
    filter_upwards [h1, h2] with y hy1 hy2 hyA
    rw [hy1]
    exact Finset.sum_eq_zero fun i _ => hy2 i hyA
  have hzero_int : ∫ y in A, ‖(S.1 : Space3 → Space3) y‖ ^ 2 = 0 := by
    have hle_N : ∀ N : ℕ, ∫ y in A, ‖(S.1 : Space3 → Space3) y‖ ^ 2 ≤
        ‖S - ∑ i ∈ Finset.range N, f i‖ ^ 2 := by
      intro N
      have hcongr : ∀ᵐ y ∂(volume.restrict A),
          ‖(S.1 : Space3 → Space3) y‖ ^ 2 =
            ‖((S - ∑ i ∈ Finset.range N, f i).1 : Space3 → Space3) y‖ ^ 2 := by
        filter_upwards [ae_restrict_mem hA,
          ae_restrict_of_ae (s := A) (Lp.coeFn_sub S.1 (∑ i ∈ Finset.range N, f i).1),
          ae_restrict_of_ae (s := A) (hpart_van N)] with y hyA hsub hvanN
        have h1 : ((S - ∑ i ∈ Finset.range N, f i).1 : Space3 → Space3) y =
            (S.1 : Space3 → Space3) y - ((∑ i ∈ Finset.range N, f i).1 : Space3 → Space3) y := hsub
        rw [h1, hvanN hyA, sub_zero]
      rw [integral_congr_ae hcongr]
      calc ∫ y in A, ‖((S - ∑ i ∈ Finset.range N, f i).1 : Space3 → Space3) y‖ ^ 2
          ≤ ∫ y : Space3, ‖((S - ∑ i ∈ Finset.range N, f i).1 : Space3 → Space3) y‖ ^ 2 :=
            setIntegral_le_integral (integrable_norm_sq_energySpace (S - ∑ i ∈ Finset.range N, f i))
              (Eventually.of_forall fun _ => sq_nonneg _)
        _ = ‖S - ∑ i ∈ Finset.range N, f i‖ ^ 2 :=
            integral_norm_sq_eq_norm_sq (S - ∑ i ∈ Finset.range N, f i).1
    have hlim0 : Tendsto (fun N : ℕ => ‖S - ∑ i ∈ Finset.range N, f i‖ ^ 2) atTop (𝓝 0) := by
      have h0 := tendsto_iff_norm_sub_tendsto_zero.mp hpart_lim
      have h1 : Tendsto (fun N => ‖S - ∑ i ∈ Finset.range N, f i‖) atTop (𝓝 0) :=
        h0.congr fun N => norm_sub_rev _ S
      simpa only [zero_pow (by norm_num : 2 ≠ 0)] using h1.pow 2
    exact le_antisymm (ge_of_tendsto hlim0 (Eventually.of_forall hle_N))
      (integral_nonneg fun _ => sq_nonneg _)
  have hae_A : (fun y : Space3 => ‖(S.1 : Space3 → Space3) y‖ ^ 2) =ᵐ[volume.restrict A] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      (integrable_norm_sq_energySpace S).integrableOn).mp hzero_int
  rw [Filter.EventuallyEq, ae_restrict_iff' hA] at hae_A
  filter_upwards [hae_A] with y hy hyA
  have hsq0 : ‖(S.1 : Space3 → Space3) y‖ ^ 2 = 0 := hy hyA
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Full assembly of `Corollary 7.1` from Section 2 localization, Section 3 spectral gap `a`,
and `sec7_holder_and_dimH_lower_bound`. -/
theorem corollary_7_1_of_bridges
    (c : CIJPProfileData)
    (hsec2 : ∀ η : ℝ, 0 < η →
      ∃ (θ : SmoothRadialCutoff) (ρ : ℝ) (ψ : EnergySpace),
        0 < ρ ∧
        SmoothOffOriginCoreSupportedIn ψ c.U0 η ∧
        ((ψ.1 : Space3 → Space3) =ᵐ[volume] localizedField c.U0 (θ.dilate ρ)) ∧
        ‖ψ‖ < η)
    (hgap : ∃ a : ℝ, c.lam < a ∧ a < (1 : ℝ) / 4 ∧ Nonempty (SpectralSplitAt c a))
    (hsec7 : ∀ (a : ℝ) (_ha1 : c.lam < a) (_ha2 : a < (1 : ℝ) / 4) (_sp : SpectralSplitAt c a)
      (θ : SmoothRadialCutoff) {m : ℕ} (_hm : 1 ≤ m) (cfg : SeparatedCenters m)
      (psiAt : Fin m → EnergySpace),
      (∀ i : Fin m, ((psiAt i).1 : Space3 → Space3) =ᵐ[volume]
        fun x => localizedField c.U0 (θ.dilate (cfg.radii i)) (x - cfg.centers i)) →
      ∀ (g : EnergySpace), (∀ i : Fin m, CenteredBound g (cfg.centers i)) →
      ∀ T : ℝ, 0 < T →
        (m : ℝ≥0∞) * ENNReal.ofReal ((a - c.lam) / (a + (3 : ℝ) / 4)) ≤
          dimH (SolutionSetOn T (g + ∑ i : Fin m, psiAt i))) :
    ∀ η : ℝ, 0 < η →
      ∃ Ψ : EnergySpace,
        HasSupportStrictlyInBall Ψ η ∧
        ‖Ψ‖ < η ∧
        IsPrevalentWitnessed { v : EnergySpace | HasInfiniteDimSolutions v }
          (translationCubeMeasure Ψ) := by
  intro η hη
  obtain ⟨a, ha1, ha2, ⟨sp⟩⟩ := hgap
  obtain ⟨θ, ρ0, ψ0, hρ0, hsupp0, hψ0_ae, _⟩ := hsec2 1 one_pos
  -- Choose geometric centers `x_i = 2^{-(i+1)} (η/2) e_0` inside `B_{η/2}(0)` and scales `λ_i > 0`
  -- so `ρ_i = λ_i * ρ0 ≤ 2^{-(i+3)} (η/2)` and `‖dilateH λ_i ψ0‖ = √λ_i * ‖ψ0‖ < η / 2^{i+2}`
  let xOff : ℕ → Space3 := fun i => ((1 / 2 : ℝ) ^ (i + 1) * (η / 2)) • basis3 0
  let rCap : ℕ → ℝ := fun i => (1 / 2 : ℝ) ^ (i + 3) * (η / 2)
  have hrCap_pos : ∀ i : ℕ, 0 < rCap i := fun i => by dsimp [rCap]; positivity
  -- Choose scale `lam i > 0` so `lam i * ρ0 ≤ rCap i` and `lam i * 1 ≤ rCap i` and `√(lam i) * ‖ψ0‖ < η / 2^{i+2}`
  let lam : ℕ → ℝ := fun i =>
    min (rCap i / max ρ0 1) ((η / ((2 : ℝ) ^ (i + 2) * (‖ψ0‖ + 1))) ^ 2)
  have hlam_pos : ∀ i : ℕ, 0 < lam i := fun i => by
    dsimp [lam]
    refine lt_min (div_pos (hrCap_pos i) (lt_of_lt_of_le one_pos (le_max_right _ _))) ?_
    have : 0 < ‖ψ0‖ + 1 := by linarith [norm_nonneg ψ0]
    positivity
  let rho : ℕ → ℝ := fun i => lam i * ρ0
  have hrho_pos : ∀ i : ℕ, 0 < rho i := fun i => mul_pos (hlam_pos i) hρ0
  have hrho_le_cap : ∀ i : ℕ, rho i ≤ rCap i := fun i => by
    have h1 : lam i ≤ rCap i / max ρ0 1 := min_le_left _ _
    have hmax : ρ0 ≤ max ρ0 1 := le_max_left _ _
    have hmax_pos : 0 < max ρ0 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    calc lam i * ρ0 ≤ (rCap i / max ρ0 1) * ρ0 := mul_le_mul_of_nonneg_right h1 hρ0.le
      _ ≤ (rCap i / max ρ0 1) * max ρ0 1 := mul_le_mul_of_nonneg_left hmax (by positivity)
      _ = rCap i := div_mul_cancel₀ _ hmax_pos.ne'
  have hlam_le_cap : ∀ i : ℕ, lam i ≤ rCap i := fun i => by
    have h1 : lam i ≤ rCap i / max ρ0 1 := min_le_left _ _
    have hmax : 1 ≤ max ρ0 1 := le_max_right _ _
    exact h1.trans (div_le_self (hrCap_pos i).le hmax)
  let psi : ℕ → EnergySpace := fun i => dilateH (lam i) (hlam_pos i) ψ0
  let termH : ℕ → EnergySpace := fun i => tauH (xOff i) (psi i)
  have hnorm_term : ∀ i : ℕ, ‖termH i‖ ≤ η * (1 / 2 : ℝ) ^ (i + 2) := by
    intro i
    rw [norm_tauH, norm_dilateH]
    have hsq : Real.sqrt (lam i) ≤ η / ((2 : ℝ) ^ (i + 2) * (‖ψ0‖ + 1)) := by
      have hle : lam i ≤ (η / ((2 : ℝ) ^ (i + 2) * (‖ψ0‖ + 1))) ^ 2 := min_le_right _ _
      have hnn : 0 ≤ η / ((2 : ℝ) ^ (i + 2) * (‖ψ0‖ + 1)) := by
        have : 0 < ‖ψ0‖ + 1 := by linarith [norm_nonneg ψ0]
        positivity
      calc Real.sqrt (lam i) ≤ Real.sqrt ((η / ((2 : ℝ) ^ (i + 2) * (‖ψ0‖ + 1))) ^ 2) :=
            Real.sqrt_le_sqrt hle
        _ = η / ((2 : ℝ) ^ (i + 2) * (‖ψ0‖ + 1)) := Real.sqrt_sq hnn
    have hle1 : ‖ψ0‖ ≤ ‖ψ0‖ + 1 := by linarith
    have hpos1 : 0 < ‖ψ0‖ + 1 := by linarith [norm_nonneg ψ0]
    calc Real.sqrt (lam i) * ‖ψ0‖
        ≤ (η / ((2 : ℝ) ^ (i + 2) * (‖ψ0‖ + 1))) * (‖ψ0‖ + 1) :=
          mul_le_mul hsq hle1 (norm_nonneg _) (by positivity)
      _ = η / (2 : ℝ) ^ (i + 2) := by field_simp [hpos1.ne']
      _ = η * (1 / 2 : ℝ) ^ (i + 2) := by rw [one_div_pow]; ring
  have hgeom_sum : Summable (fun i : ℕ => η * (1 / 2 : ℝ) ^ (i + 2)) := by
    have hg : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ i) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hshift : (fun i : ℕ => η * (1 / 2 : ℝ) ^ (i + 2)) =
        fun i : ℕ => (η * (1 / 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ i := by
      funext i; rw [pow_add]; ring
    rw [hshift]
    exact hg.mul_left _
  have hsummable_norm : Summable (fun i : ℕ => ‖termH i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_term hgeom_sum
  have hsummable : Summable termH := Summable.of_norm hsummable_norm
  let Ψ : EnergySpace := ∑' i : ℕ, termH i
  have hnorm_Ψ : ‖Ψ‖ < η := by
    have hle : ‖Ψ‖ ≤ ∑' i : ℕ, η * (1 / 2 : ℝ) ^ (i + 2) :=
      (norm_tsum_le_tsum_norm hsummable_norm).trans
        (Summable.tsum_le_tsum hnorm_term hsummable_norm hgeom_sum)
    have htsum_eq : ∑' i : ℕ, η * (1 / 2 : ℝ) ^ (i + 2) = η / 2 := by
      have hshift : (fun i : ℕ => η * (1 / 2 : ℝ) ^ (i + 2)) =
          fun i : ℕ => (η * (1 / 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ i := by
        funext i; rw [pow_add]; ring
      rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    linarith
  -- Support of each `termH i` lies inside `Metric.ball (xOff i) (rCap i) ⊆ Metric.ball 0 (η / 2)`
  have hψ0_van : ∀ᵐ y : Space3, y ∉ Metric.ball (0 : Space3) 1 → (ψ0.1 : Space3 → Space3) y = 0 := by
    rcases hsupp0 with ⟨f0, hf0_ae, _, hf0_tsupp, _⟩
    filter_upwards [hf0_ae] with y hy hnot
    rw [hy]
    exact image_eq_zero_of_notMem_tsupport (fun hmem => hnot (hf0_tsupp hmem))
  have hpsi_van : ∀ i : ℕ, ∀ᵐ y : Space3, y ∉ Metric.ball (0 : Space3) (rCap i) →
      ((psi i).1 : Space3 → Space3) y = 0 := by
    intro i
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
      (inv_ne_zero (hlam_pos i).ne')
    have hcomp := hqmp.ae hψ0_van
    filter_upwards [dilateL2_ae (hlam_pos i) ψ0.1, hcomp] with y hy1 hy2 hnot
    change ((dilateL2 (lam i) (hlam_pos i) ψ0.1) : Space3 → Space3) y = 0
    rw [hy1]
    have hnot1 : (lam i)⁻¹ • y ∉ Metric.ball (0 : Space3) 1 := by
      intro hmem
      apply hnot
      rw [Metric.mem_ball, dist_zero_right] at hmem ⊢
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hlam_pos i).le)] at hmem
      have hyl : ‖y‖ < lam i := by
        have := (inv_mul_lt_iff₀ (hlam_pos i)).mp hmem
        linarith
      exact hyl.trans_le (hlam_le_cap i)
    rw [hy2 hnot1, smul_zero]
  have hterm_van : ∀ i : ℕ, ∀ᵐ y : Space3, y ∉ Metric.ball (xOff i) (rCap i) →
      ((termH i).1 : Space3 → Space3) y = 0 := by
    intro i
    have hmp := measurePreserving_sub_right (volume : Measure Space3) (xOff i)
    have hcomp := hmp.quasiMeasurePreserving.ae (hpsi_van i)
    filter_upwards [tauL2_ae (xOff i) (psi i).1, hcomp] with y hy1 hy2 hnot
    change ((tauL2 (xOff i) (psi i).1) : Space3 → Space3) y = 0
    rw [hy1]
    apply hy2
    intro hmem
    apply hnot
    simpa [Metric.mem_ball, dist_eq_norm] using hmem
  have hnorm_basis0 : ‖basis3 0‖ = 1 := by
    simp [basis3]
  have hnorm_xOff : ∀ i : ℕ, ‖xOff i‖ = (1 / 2 : ℝ) ^ (i + 1) * (η / 2) := by
    intro i
    dsimp [xOff]
    rw [norm_smul, hnorm_basis0, mul_one, Real.norm_of_nonneg (by positivity)]
  have hball_sub_half : ∀ i : ℕ, Metric.ball (xOff i) (rCap i) ⊆ Metric.ball (0 : Space3) (η / 2) := by
    intro i y hy
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖y‖ ≤ ‖y - xOff i‖ + ‖xOff i‖ := by
      simpa [sub_add_cancel] using norm_add_le (y - xOff i) (xOff i)
    have hy1 : ‖y - xOff i‖ < rCap i := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hpow : (1 / 2 : ℝ) ^ (i + 3) + (1 / 2 : ℝ) ^ (i + 1) ≤ (5 / 8 : ℝ) := by
      have h1 : (1 / 2 : ℝ) ^ (i + 1) ≤ 1 / 2 := by
        rw [pow_add, pow_one]
        have : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have h2 : (1 / 2 : ℝ) ^ (i + 3) ≤ 1 / 8 := by
        rw [pow_add]
        have : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        norm_num; linarith
      linarith
    have hsum : rCap i + ‖xOff i‖ < η / 2 := by
      rw [hnorm_xOff i]
      dsimp [rCap]
      nlinarith
    linarith
  have hsupp_Ψ : HasSupportStrictlyInBall Ψ η := by
    refine ⟨η / 2, half_pos hη, half_lt_self hη, ?_⟩
    have hvan_all := tsum_vanish_ae_on hsummable (measurableSet_ball.compl) fun i => by
      filter_upwards [hterm_van i] with y hy hnot
      exact hy fun hmem => hnot (hball_sub_half i hmem)
    exact hvan_all
  -- Geometric pairwise separation of `xOff i` and tail separation
  have hdist_xOff : ∀ {i j : ℕ}, i < j →
      (1 / 2 : ℝ) ^ (i + 2) * (η / 2) ≤ dist (xOff i) (xOff j) := by
    intro i j hij
    rw [dist_eq_norm]
    have hsub : xOff i - xOff j =
        (((1 / 2 : ℝ) ^ (i + 1) - (1 / 2 : ℝ) ^ (j + 1)) * (η / 2)) • basis3 0 := by
      dsimp [xOff]; module
    have hj_le : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ (i + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpow_half : (1 / 2 : ℝ) ^ (i + 1) - (1 / 2 : ℝ) ^ (i + 2) = (1 / 2 : ℝ) ^ (i + 2) := by
      rw [pow_succ]; ring
    have hdiff_ge : (1 / 2 : ℝ) ^ (i + 2) ≤ (1 / 2 : ℝ) ^ (i + 1) - (1 / 2 : ℝ) ^ (j + 1) := by
      linarith
    rw [hsub, norm_smul, hnorm_basis0, mul_one,
      Real.norm_of_nonneg (mul_nonneg (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (i + 2) by positivity]) (by positivity))]
    exact mul_le_mul_of_nonneg_right hdiff_ge (by positivity)
  have hdisj_balls : ∀ (x : Space3) (i j : ℕ), i ≠ j →
      Disjoint (Metric.closedBall (x + xOff i) (rho i)) (Metric.closedBall (x + xOff j) (rho j)) := by
    intro x i j hij
    wlog hlt : i < j generalizing i j
    · exact (this j i hij.symm (by omega)).symm
    rw [Set.disjoint_left]
    intro y hyi hyj
    rw [Metric.mem_closedBall] at hyi hyj
    have htri : dist (x + xOff i) (x + xOff j) ≤ rho i + rho j := by
      calc dist (x + xOff i) (x + xOff j)
          ≤ dist (x + xOff i) y + dist y (x + xOff j) := dist_triangle _ _ _
        _ = dist y (x + xOff i) + dist y (x + xOff j) := by rw [dist_comm]
        _ ≤ rho i + rho j := add_le_add hyi hyj
    have hdist_eq : dist (x + xOff i) (x + xOff j) = dist (xOff i) (xOff j) := by
      simp [dist_eq_norm]
    have hsep := hdist_xOff hlt
    have hrj_le : rCap j ≤ (1 / 2 : ℝ) ^ (i + 4) * (η / 2) := by
      dsimp [rCap]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
    have hsum_r : rho i + rho j ≤ ((1 / 2 : ℝ) ^ (i + 3) + (1 / 2 : ℝ) ^ (i + 4)) * (η / 2) := by
      have h1 := hrho_le_cap i
      have h2 := (hrho_le_cap j).trans hrj_le
      dsimp [rCap] at h1
      linarith
    have hstrict : ((1 / 2 : ℝ) ^ (i + 3) + (1 / 2 : ℝ) ^ (i + 4)) * (η / 2) <
        (1 / 2 : ℝ) ^ (i + 2) * (η / 2) := by
      have hpow : (1 / 2 : ℝ) ^ (i + 3) + (1 / 2 : ℝ) ^ (i + 4) < (1 / 2 : ℝ) ^ (i + 2) := by
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (i + 4) := by positivity
        have h1 : (1 / 2 : ℝ) ^ (i + 3) = 2 * (1 / 2 : ℝ) ^ (i + 4) := by rw [pow_succ]; ring
        have h2 : (1 / 2 : ℝ) ^ (i + 2) = 4 * (1 / 2 : ℝ) ^ (i + 4) := by rw [pow_succ, pow_succ]; ring
        linarith
      exact mul_lt_mul_of_pos_right hpow (half_pos hη)
    linarith
  -- Show `goodSetInf xOff Ψ ⊆ { v | HasInfiniteDimSolutions v }`
  have hgood_sub : goodSetInf xOff Ψ ⊆ { v : EnergySpace | HasInfiniteDimSolutions v } := by
    intro v hv T hT
    -- Show `(m : ℝ≥0∞) * ENNReal.ofReal α ≤ dimH (SolutionSetOn T v)` for every `m ≥ 1`
    let α : ℝ := (a - c.lam) / (a + (3 : ℝ) / 4)
    have hα_pos : 0 < α := div_pos (sub_pos.mpr ha1) (by linarith [c.lam_bounds.1])
    have hdim_ge : ∀ m : ℕ, 1 ≤ m → (m : ℝ≥0∞) * ENNReal.ofReal α ≤ dimH (SolutionSetOn T v) := by
      intro m hm
      rw [goodSetInf, Set.mem_iInter] at hv
      have hvm := hv m
      rw [Set.mem_iUnion] at hvm
      rcases hvm with ⟨k, x, _, hbd⟩
      -- Split `tauH x Ψ = ∑_{i < m} tauH (x + xOff i) (psi i) + tail_m`
      have hsumm_x : Summable (fun i : ℕ => tauH x (termH i)) := by
        refine Summable.of_norm_bounded (g := fun i : ℕ => η * (1 / 2 : ℝ) ^ (i + 2)) ?_ fun i => ?_
        · have hg : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ i) :=
            summable_geometric_of_lt_one (by norm_num) (by norm_num)
          have hshift : (fun i : ℕ => η * (1 / 2 : ℝ) ^ (i + 2)) =
              fun i : ℕ => (η * (1 / 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ i := by
            funext i; rw [pow_add]; ring
          rw [hshift]; exact hg.mul_left _
        · rw [norm_tauH]; exact hnorm_term i
      let tail_m : EnergySpace := ∑' j : ℕ, tauH x (termH (j + m))
      have hsplit : tauH x Ψ = (∑ i : Fin m, tauH (x + xOff i.1) (psi i.1)) + tail_m := by
        have h1 : tauH x Ψ = ∑' i : ℕ, tauH x (termH i) := tauH_tsum x hsummable
        rw [h1, ← hsumm_x.sum_add_tsum_nat_add m]
        congr 1
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (tauH_add_shift x (xOff i.1) (psi i.1)).symm
      -- `tail_m` vanishes near `x + xOff i` for every `i : Fin m`
      let g_m : EnergySpace := (v - tauH x Ψ) + tail_m
      have hgm_bd : ∀ i : Fin m, CenteredBound g_m (x + xOff i.1) := by
        intro i
        let δ_i : ℝ := (1 / 2 : ℝ) ^ (i.1 + 4) * (η / 2)
        have hδ_pos : 0 < δ_i := by dsimp [δ_i]; positivity
        have htail_van : ∀ᵐ y : Space3, y ∈ Metric.ball (x + xOff i.1) δ_i →
            (tail_m.1 : Space3 → Space3) y = 0 := by
          refine tsum_vanish_ae_on (hsumm_x.comp_injective (add_left_injective m)) measurableSet_ball
            fun j => ?_
          have hmp := measurePreserving_sub_right (volume : Measure Space3) x
          have hcomp := hmp.quasiMeasurePreserving.ae (hterm_van (j + m))
          filter_upwards [tauL2_ae x (termH (j + m)).1, hcomp] with y hy1 hy2 hy_ball
          change ((tauL2 x (termH (j + m)).1) : Space3 → Space3) y = 0
          rw [hy1]
          apply hy2
          intro hmem_j
          -- Contradiction: `y ∈ B(x + xOff i, δ_i)` and `y - x ∈ B(xOff (j + m), rCap (j + m))`
          have hij : i.1 < j + m := Nat.lt_of_lt_of_le i.2 (Nat.le_add_left m j)
          have hsep := hdist_xOff hij
          have hd1 : dist (y - x) (xOff i.1) < δ_i := by
            have h := Metric.mem_ball.mp hy_ball
            simpa [dist_eq_norm, sub_add_eq_sub_sub] using h
          have hd2 : dist (y - x) (xOff (j + m)) < rCap (j + m) := Metric.mem_ball.mp hmem_j
          have htri : dist (xOff i.1) (xOff (j + m)) < δ_i + rCap (j + m) := by
            calc dist (xOff i.1) (xOff (j + m))
                ≤ dist (xOff i.1) (y - x) + dist (y - x) (xOff (j + m)) := dist_triangle _ _ _
              _ = dist (y - x) (xOff i.1) + dist (y - x) (xOff (j + m)) := by rw [dist_comm]
              _ < δ_i + rCap (j + m) := add_lt_add hd1 hd2
          have hrj_le : rCap (j + m) ≤ (1 / 2 : ℝ) ^ (i.1 + 4) * (η / 2) := by
            dsimp [rCap]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
          have hpow : (1 / 2 : ℝ) ^ (i.1 + 4) + (1 / 2 : ℝ) ^ (i.1 + 4) < (1 / 2 : ℝ) ^ (i.1 + 2) := by
            have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (i.1 + 4) := by positivity
            have h2 : (1 / 2 : ℝ) ^ (i.1 + 2) = 4 * (1 / 2 : ℝ) ^ (i.1 + 4) := by
              rw [pow_succ, pow_succ]; ring
            linarith
          have hlt2 : δ_i + rCap (j + m) < (1 / 2 : ℝ) ^ (i.1 + 2) * (η / 2) := by
            dsimp [δ_i]
            nlinarith [mul_lt_mul_of_pos_right hpow (half_pos hη)]
          linarith
        exact centeredBound_add_of_vanish_near hδ_pos ⟨(k : ℝ), hbd i⟩ htail_van
      let cfg : SeparatedCenters m :=
        { centers := fun i => x + xOff i.1
          radii := fun i => rho i.1
          radii_pos := fun i => hrho_pos i.1
          disjoint_balls := fun i j hij => hdisj_balls x i.1 j.1 (fun h => hij (Fin.ext h)) }
      let psiAt : Fin m → EnergySpace := fun i => tauH (x + xOff i.1) (psi i.1)
      have hpsiAt_ae : ∀ i : Fin m, ((psiAt i).1 : Space3 → Space3) =ᵐ[volume]
          fun y => localizedField c.U0 (θ.dilate (cfg.radii i)) (y - cfg.centers i) := by
        intro i
        have hdil_ae : ((psi i.1).1 : Space3 → Space3) =ᵐ[volume]
            localizedField c.U0 (θ.dilate (rho i.1)) := by
          have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
            (inv_ne_zero (hlam_pos i.1).ne')
          have hcomp := hqmp.ae hψ0_ae
          have hne0 : ∀ᵐ y : Space3, y ≠ 0 := by
            rw [ae_iff]
            simp only [not_not]
            exact measure_singleton 0
          filter_upwards [dilateL2_ae (hlam_pos i.1) ψ0.1, hcomp, hne0] with y hy1 hy2 hy0
          change ((dilateL2 (lam i.1) (hlam_pos i.1) ψ0.1) : Space3 → Space3) y = _
          rw [hy1, hy2, ← localizedField_dilate_eq c θ hρ0 (hlam_pos i.1) y hy0]
        have hmp := measurePreserving_sub_right (volume : Measure Space3) (x + xOff i.1)
        have hcomp := hmp.quasiMeasurePreserving.ae hdil_ae
        filter_upwards [tauL2_ae (x + xOff i.1) (psi i.1).1, hcomp] with y hy1 hy2
        exact hy1.trans hy2
      have hv_eq : g_m + ∑ i : Fin m, psiAt i = v := by
        dsimp [g_m, psiAt]
        calc (v - tauH x Ψ) + tail_m + ∑ i : Fin m, tauH (x + xOff i.1) (psi i.1)
            = (v - tauH x Ψ) + ((∑ i : Fin m, tauH (x + xOff i.1) (psi i.1)) + tail_m) := by abel
          _ = (v - tauH x Ψ) + tauH x Ψ := by rw [← hsplit]
          _ = v := sub_add_cancel v _
      have hlb := hsec7 a ha1 ha2 sp θ hm cfg psiAt hpsiAt_ae g_m hgm_bd T hT
      rwa [hv_eq] at hlb
    -- Since `(m : ℝ≥0∞) * ENNReal.ofReal α ≤ dimH (SolutionSetOn T v)` for all `m ≥ 1` and `α > 0`, `dimH = ⊤`
    rw [eq_top_iff]
    by_contra hlt
    have hfin : dimH (SolutionSetOn T v) < ⊤ := lt_top_iff_ne_top.mpr (fun h => hlt (by rw [h]))
    let Mreal : ℝ := (dimH (SolutionSetOn T v)).toReal
    obtain ⟨m0, hm0⟩ := exists_nat_gt (Mreal / α)
    let m : ℕ := max m0 1
    have hm1 : 1 ≤ m := le_max_right _ _
    have hbound := hdim_ge m hm1
    have hα_ne0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα_pos).ne'
    have hcast : (m : ℝ≥0∞) * ENNReal.ofReal α = ENNReal.ofReal ((m : ℝ) * α) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
    rw [hcast] at hbound
    have hle_real : (m : ℝ) * α ≤ Mreal := by
      have := ENNReal.toReal_mono hfin.ne hbound
      rwa [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg m) hα_pos.le)] at this
    have hm_gt : Mreal / α < (m : ℝ) :=
      hm0.trans_le (by exact_mod_cast le_max_left m0 1)
    have := (div_lt_iff₀ hα_pos).mp hm_gt
    linarith
  refine ⟨Ψ, hsupp_Ψ, hnorm_Ψ, ?_⟩
  obtain ⟨hprob, E, hEsub, hEmeas, hEnull⟩ := isHaarNullWitnessed_compl_goodSetInf xOff Ψ
  have hcompl_sub : { v : EnergySpace | HasInfiniteDimSolutions v }ᶜ ⊆ (goodSetInf xOff Ψ)ᶜ :=
    Set.compl_subset_compl.mpr hgood_sub
  exact ⟨hprob, E, hcompl_sub.trans hEsub, hEmeas, hEnull⟩

end LaneA

end NavierStokesPrevalence
