-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Fourier
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.RieszPressure

open scoped BigOperators ContDiff ENNReal FourierTransform ComplexConjugate RealInnerProductSpace
open MeasureTheory Filter Topology

/-! # Dyadic decomposition of a homogeneous symbol -/

/-- A fixed smooth cutoff around the origin. -/
noncomputable def originBump : ContDiffBump (0 : Space3) := ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- One dyadic piece of the symbol `m`. -/
noncomputable def dyadicPiece (m : Space3 → ℂ) (ξ : Space3) : ℂ := ((originBump ξ - originBump ((2 : ℝ) • ξ) : ℝ) : ℂ) * m ξ

theorem dyadicPiece_eq_zero_near (m : Space3 → ℂ) {ξ : Space3} (hξ : ‖ξ‖ ≤ 1 / 2) : dyadicPiece m ξ = 0 := by
  have h1 : originBump ξ = 1 := originBump.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff]; exact hξ.trans (by norm_num [originBump]))
  have h2 : originBump ((2 : ℝ) • ξ) = 1 := originBump.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_two]
    change 2 * ‖ξ‖ ≤ 1
    linarith)
  simp [dyadicPiece, h1, h2]

theorem dyadicPiece_eq_zero_far (m : Space3 → ℂ) {ξ : Space3} (hξ : 2 ≤ ‖ξ‖) : dyadicPiece m ξ = 0 := by
  have h1 : originBump ξ = 0 := originBump.zero_of_le_dist (by rw [dist_zero_right]; exact hξ)
  have h2 : originBump ((2 : ℝ) • ξ) = 0 := originBump.zero_of_le_dist (by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_two]
    change 2 ≤ 2 * ‖ξ‖
    linarith)
  simp [dyadicPiece, h1, h2]

theorem contDiff_dyadicPiece {m : Space3 → ℂ} (hsm : ∀ ξ : Space3, ξ ≠ 0 → ContDiffAt ℝ ∞ m ξ) : ContDiff ℝ ∞ (dyadicPiece m) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = 0
  · have : dyadicPiece m =ᶠ[𝓝 ξ] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds ξ (by norm_num : (0 : ℝ) < 1 / 2)] with ζ hζ
      rw [hξ, mem_ball_zero_iff] at hζ
      exact dyadicPiece_eq_zero_near m hζ.le
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have h1 : ContDiff ℝ ∞ fun ξ : Space3 => originBump ξ - originBump ((2 : ℝ) • ξ) :=
      originBump.contDiff.sub (originBump.contDiff.comp (contDiff_const_smul _))
    exact (Complex.ofRealCLM.contDiff.comp h1).contDiffAt.mul (hsm ξ hξ)

theorem hasCompactSupport_dyadicPiece (m : Space3 → ℂ) : HasCompactSupport (dyadicPiece m) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Space3) 2) fun ξ hξ => by
    rw [mem_closedBall_zero_iff, not_le] at hξ
    exact dyadicPiece_eq_zero_far m hξ.le

/-- The kernel of a dyadic piece is bounded and decays like the fourth power. -/
theorem exists_dyadic_kernel_bound {m : Space3 → ℂ} (hsm : ∀ ξ : Space3, ξ ≠ 0 → ContDiffAt ℝ ∞ m ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Space3, ‖𝓕⁻ (dyadicPiece m) z‖ ≤ C ∧ ‖z‖ ^ 4 * ‖𝓕⁻ (dyadicPiece m) z‖ ≤ C := by
  set G : SchwartzMap Space3 ℂ := (hasCompactSupport_dyadicPiece m).toSchwartzMap (contDiff_dyadicPiece hsm) with hG
  have hGc : ((𝓕⁻ G : SchwartzMap Space3 ℂ) : Space3 → ℂ) = 𝓕⁻ (dyadicPiece m) := SchwartzMap.fourierInv_coe G
  obtain ⟨C0, hC0, h0⟩ := (𝓕⁻ G : SchwartzMap Space3 ℂ).decay 0 0
  obtain ⟨C4, hC4, h4⟩ := (𝓕⁻ G : SchwartzMap Space3 ℂ).decay 4 0
  refine ⟨max C0 C4, lt_max_of_lt_left hC0, fun z => ⟨?_, ?_⟩⟩
  · have := h0 z
    rw [norm_iteratedFDeriv_zero, hGc, pow_zero, one_mul] at this
    exact this.trans (le_max_left _ _)
  · have := h4 z
    rw [norm_iteratedFDeriv_zero, hGc] at this
    exact this.trans (le_max_right _ _)

theorem fourierInv_comp_smul (F : Space3 → ℂ) {c : ℝ} (hc : 0 < c) (z : Space3) :
    𝓕⁻ (fun ξ => F (c • ξ)) z = ((c ^ 3)⁻¹ : ℝ) • 𝓕⁻ F (c⁻¹ • z) := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure Space3)
    (fun ξ => Real.fourierChar ⟪ξ, c⁻¹ • z⟫ • F ξ) c (hR := hc.le)
  rw [finrank_euclideanSpace_fin] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

/-- The elementary inequality behind the telescoping sum. -/
theorem min_le_telescope {u : ℝ} (hu : 0 < u) : min u (1 / u) ≤ 6 * (u / (1 + u) - (u / 2) / (1 + u / 2)) := by
  have h1 : u / (1 + u) - (u / 2) / (1 + u / 2) = u / ((1 + u) * (2 + u)) := by field_simp; ring
  rw [h1]
  rcases le_total u 1 with h | h
  · refine (min_le_left _ _).trans ?_
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul h h hu.le zero_le_one]
  · refine (min_le_right _ _).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ hu (by positivity)]
    nlinarith

theorem sum_min_le (u : ℝ) (hu : 0 < u) (n : ℕ) :
    ∑ j ∈ Finset.range n, min (u / 2 ^ j) (1 / (u / 2 ^ j)) ≤ 6 := by
  set P : ℕ → ℝ := fun j => (u / 2 ^ j) / (1 + u / 2 ^ j) with hP
  have hstep : ∀ j, min (u / 2 ^ j) (1 / (u / 2 ^ j)) ≤ 6 * (P j - P (j + 1)) := by
    intro j
    have h := min_le_telescope (u := u / 2 ^ j) (by positivity)
    have h2 : u / 2 ^ (j + 1) = u / 2 ^ j / 2 := by rw [pow_succ]; field_simp
    simpa only [hP, h2] using h
  calc ∑ j ∈ Finset.range n, min (u / 2 ^ j) (1 / (u / 2 ^ j)) ≤ ∑ j ∈ Finset.range n, 6 * (P j - P (j + 1)) :=
        Finset.sum_le_sum fun j _ => hstep j
    _ = 6 * (P 0 - P n) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ 6 := by
        have h1 : P 0 ≤ 1 := by
          simp only [hP, pow_zero, div_one]
          rw [div_le_one (by positivity)]; linarith
        have h2 : 0 ≤ P n := by positivity
        linarith

/-- The scale `2^{j-N}`. -/
noncomputable def dyadicScale (N j : ℕ) : ℝ := 2 ^ j / 2 ^ N

theorem dyadicScale_pos (N j : ℕ) : 0 < dyadicScale N j := by unfold dyadicScale; positivity

/-- The truncated symbol. -/
noncomputable def truncSym (m : Space3 → ℂ) (N : ℕ) (ξ : Space3) : ℂ :=
  ∑ j ∈ Finset.range (2 * N), dyadicPiece m (dyadicScale N j • ξ)

theorem truncSym_eq {m : Space3 → ℂ} (hhom : ∀ (c : ℝ) (ξ : Space3), 0 < c → m (c • ξ) = m ξ) (N : ℕ) (ξ : Space3) :
    truncSym m N ξ = ((originBump (dyadicScale N 0 • ξ) - originBump (dyadicScale N (2 * N) • ξ) : ℝ) : ℂ) * m ξ := by
  have h1 : ∀ j, dyadicPiece m (dyadicScale N j • ξ) =
      ((originBump (dyadicScale N j • ξ) - originBump (dyadicScale N (j + 1) • ξ) : ℝ) : ℂ) * m ξ := by
    intro j
    have h2 : (2 : ℝ) • dyadicScale N j • ξ = dyadicScale N (j + 1) • ξ := by
      rw [smul_smul]; congr 1; unfold dyadicScale; rw [pow_succ]; ring
    rw [dyadicPiece, hhom _ _ (dyadicScale_pos N j), h2]
  rw [truncSym, Finset.sum_congr rfl fun j _ => h1 j, ← Finset.sum_mul, ← Complex.ofReal_sum,
    Finset.sum_range_sub' (fun j => originBump (dyadicScale N j • ξ))]

theorem isSymbol_truncSym {m : Space3 → ℂ} {B : ℝ} (hm : IsSymbol m B)
    (hhom : ∀ (c : ℝ) (ξ : Space3), 0 < c → m (c • ξ) = m ξ) (N : ℕ) : IsSymbol (truncSym m N) B where
  measurable := by
    have h : truncSym m N = fun ξ => ((originBump (dyadicScale N 0 • ξ) - originBump (dyadicScale N (2 * N) • ξ) : ℝ) : ℂ) * m ξ :=
      funext fun ξ => truncSym_eq hhom N ξ
    rw [h]
    refine Measurable.mul ?_ hm.measurable
    have h1 : ∀ c : ℝ, Continuous fun ξ : Space3 => originBump (c • ξ) := fun c => originBump.continuous.comp (continuous_const_smul c)
    exact (Complex.continuous_ofReal.comp ((h1 _).sub (h1 _))).measurable
  bound ξ := by
    rw [truncSym_eq hhom, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |originBump (dyadicScale N 0 • ξ) - originBump (dyadicScale N (2 * N) • ξ)| ≤ 1 := by
      rw [abs_le]
      constructor <;>
        linarith [originBump.nonneg (x := dyadicScale N 0 • ξ), originBump.le_one (x := dyadicScale N 0 • ξ),
          originBump.nonneg (x := dyadicScale N (2 * N) • ξ), originBump.le_one (x := dyadicScale N (2 * N) • ξ)]
    calc _ ≤ 1 * ‖m ξ‖ := by gcongr
      _ ≤ B := by rw [one_mul]; exact hm.bound ξ
  herm ξ := by
    rw [truncSym_eq hhom, truncSym_eq hhom, map_mul, Complex.conj_ofReal, hm.herm, smul_neg, smul_neg, originBump.neg, originBump.neg]

theorem tendsto_truncSym {m : Space3 → ℂ} (hhom : ∀ (c : ℝ) (ξ : Space3), 0 < c → m (c • ξ) = m ξ) {ξ : Space3} (hξ : ξ ≠ 0) :
    Tendsto (fun N => truncSym m N ξ) atTop (𝓝 (m ξ)) := by
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hlim : Tendsto (fun N : ℕ => (2 : ℝ) ^ N) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hlim.eventually_ge_atTop ‖ξ‖, hlim.eventually_ge_atTop (2 / ‖ξ‖)] with N h1 h2
  have hN : (0 : ℝ) < 2 ^ N := by positivity
  have e1 : originBump (dyadicScale N 0 • ξ) = 1 := originBump.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (dyadicScale_pos _ _)]
    change (2 : ℝ) ^ 0 / 2 ^ N * ‖ξ‖ ≤ 1
    rw [pow_zero, div_mul_eq_mul_div, one_mul, div_le_one hN]
    exact h1)
  have e2 : originBump (dyadicScale N (2 * N) • ξ) = 0 := originBump.zero_of_le_dist (by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (dyadicScale_pos _ _)]
    change 2 ≤ (2 : ℝ) ^ (2 * N) / 2 ^ N * ‖ξ‖
    have h3 : (2 : ℝ) ^ (2 * N) / 2 ^ N = 2 ^ N := by rw [two_mul, pow_add]; field_simp
    rw [h3]
    exact (div_le_iff₀ hpos).1 h2)
  rw [truncSym_eq hhom, e1, e2]
  simp

theorem integrable_dyadicPiece_smul {m : Space3 → ℂ} (hsm : ∀ ξ : Space3, ξ ≠ 0 → ContDiffAt ℝ ∞ m ξ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : Space3 => dyadicPiece m (c • ξ)) (volume : Measure Space3) :=
  ((contDiff_dyadicPiece hsm).continuous.integrable_of_hasCompactSupport (hasCompactSupport_dyadicPiece m)).comp_smul hc.ne'

theorem integrable_truncSym {m : Space3 → ℂ} (hsm : ∀ ξ : Space3, ξ ≠ 0 → ContDiffAt ℝ ∞ m ξ) (N : ℕ) :
    Integrable (truncSym m N) (volume : Measure Space3) :=
  integrable_finsetSum _ fun j _ => integrable_dyadicPiece_smul hsm (dyadicScale_pos N j)

theorem fourierInv_truncSym {m : Space3 → ℂ} (hsm : ∀ ξ : Space3, ξ ≠ 0 → ContDiffAt ℝ ∞ m ξ) (N : ℕ) (z : Space3) :
    𝓕⁻ (truncSym m N) z = ∑ j ∈ Finset.range (2 * N), 𝓕⁻ (fun ξ => dyadicPiece m (dyadicScale N j • ξ)) z := by
  simp only [Real.fourierInv_eq]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [truncSym, Finset.smul_sum]
  · intro j _
    have h := (Real.fourierIntegral_convergent_iff (-z)).2 (integrable_dyadicPiece_smul hsm (dyadicScale_pos N j))
    simpa using h

/-- The kernels of the truncated symbols are bounded by `D / |z|³`, uniformly in the truncation. -/
theorem exists_truncSym_kernel_bound {m : Space3 → ℂ} (hsm : ∀ ξ : Space3, ξ ≠ 0 → ContDiffAt ℝ ∞ m ξ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N : ℕ) (z : Space3), ‖z‖ ^ 3 * ‖𝓕⁻ (truncSym m N) z‖ ≤ D := by
  obtain ⟨C, hC, hK⟩ := exists_dyadic_kernel_bound hsm
  refine ⟨6 * C, by positivity, fun N z => ?_⟩
  by_cases hz : z = 0
  · rw [hz]; simp; positivity
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  set u : ℝ := ‖z‖ * 2 ^ N with hu
  have hupos : 0 < u := by positivity
  have hterm : ∀ j, ‖z‖ ^ 3 * ‖𝓕⁻ (fun ξ => dyadicPiece m (dyadicScale N j • ξ)) z‖ ≤ C * min (u / 2 ^ j) (1 / (u / 2 ^ j)) := by
    intro j
    set c := dyadicScale N j with hc
    have hcpos : 0 < c := dyadicScale_pos N j
    have hv : u / 2 ^ j = ‖c⁻¹ • z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hcpos), hc, hu, dyadicScale]
      field_simp
    have hvpos : 0 < ‖c⁻¹ • z‖ := by rw [← hv]; positivity
    obtain ⟨h1, h2⟩ := hK (c⁻¹ • z)
    set k := ‖𝓕⁻ (dyadicPiece m) (c⁻¹ • z)‖ with hk
    have hk0 : 0 ≤ k := norm_nonneg _
    have h3 : ‖z‖ ^ 3 * ‖𝓕⁻ (fun ξ => dyadicPiece m (c • ξ)) z‖ = ‖c⁻¹ • z‖ ^ 3 * k := by
      rw [fourierInv_comp_smul _ hcpos, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hcpos),
        abs_of_pos (inv_pos.2 (pow_pos hcpos 3)), ← hk]
      field_simp
    rw [h3, hv]
    set v := ‖c⁻¹ • z‖ with hvdef
    rw [mul_min_of_nonneg _ _ hC.le]
    refine le_min ?_ ?_
    · rcases le_total v 1 with h | h
      · calc v ^ 3 * k ≤ v ^ 1 * C := by
              have := pow_le_pow_of_le_one hvpos.le h (by norm_num : 1 ≤ 3)
              gcongr
          _ = C * v := by ring
      · have h5 : v ^ 3 * k ≤ v ^ 4 * k := by
          have := pow_le_pow_right₀ h (by norm_num : 3 ≤ 4)
          gcongr
        nlinarith
    · rw [mul_one_div, le_div_iff₀ hvpos]
      calc v ^ 3 * k * v = v ^ 4 * k := by ring
        _ ≤ C := h2
  rw [fourierInv_truncSym hsm]
  calc ‖z‖ ^ 3 * ‖∑ j ∈ Finset.range (2 * N), 𝓕⁻ (fun ξ => dyadicPiece m (dyadicScale N j • ξ)) z‖
      ≤ ‖z‖ ^ 3 * ∑ j ∈ Finset.range (2 * N), ‖𝓕⁻ (fun ξ => dyadicPiece m (dyadicScale N j • ξ)) z‖ := by
        gcongr; exact norm_sum_le _ _
    _ = ∑ j ∈ Finset.range (2 * N), ‖z‖ ^ 3 * ‖𝓕⁻ (fun ξ => dyadicPiece m (dyadicScale N j • ξ)) z‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ Finset.range (2 * N), C * min (u / 2 ^ j) (1 / (u / 2 ^ j)) := Finset.sum_le_sum fun j _ => hterm j
    _ = C * ∑ j ∈ Finset.range (2 * N), min (u / 2 ^ j) (1 / (u / 2 ^ j)) := (Finset.mul_sum _ _ _).symm
    _ ≤ C * 6 := by gcongr; exact sum_min_le u hupos _
    _ = 6 * C := by ring

end NavierStokesPrevalence.RieszPressure
