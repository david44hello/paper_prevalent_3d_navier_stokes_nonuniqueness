-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.HeatTests

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # The maximum principle for the heat equation on `ℝ³` in the class of linear growth -/

lemma second_deriv_nonpos {f f₁ : ℝ → ℝ} {L t₀ : ℝ} (h1 : ∀ t, HasDerivAt f (f₁ t) t)
    (h2 : HasDerivAt f₁ L t₀) (hmax : IsLocalMax f t₀) : L ≤ 0 := by
  by_contra hL
  rw [not_le] at hL
  have hd : deriv f = f₁ := funext fun t => (h1 t).deriv
  have hdd : deriv (deriv f) t₀ = L := by rw [hd]; exact h2.deriv
  have hmin : IsLocalMin f t₀ :=
    isLocalMin_of_deriv_deriv_pos (by rw [hdd]; exact hL) hmax.deriv_eq_zero (h1 t₀).continuousAt
  have hconst : f =ᶠ[𝓝 t₀] fun _ => f t₀ := by
    filter_upwards [hmax, hmin] with t ha hb using le_antisymm ha hb
  have h3 : deriv f =ᶠ[𝓝 t₀] fun _ => (0 : ℝ) := by
    filter_upwards [hconst.deriv] with t ht
    rw [ht]
    simp
  have h4 : deriv (deriv f) t₀ = 0 := by
    rw [h3.deriv_eq]
    simp
  linarith

lemma deriv_nonneg_of_left_max {φ : ℝ → ℝ} {D a s : ℝ} (has : a < s) (hd : HasDerivAt φ D s)
    (hmax : ∀ r ∈ Set.Ioo a s, φ r ≤ φ s) : 0 ≤ D := by
  have h1 : Tendsto (slope φ s) (𝓝[<] s) (𝓝 D) :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono s fun r hr => ne_of_lt hr)
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT has] with r hr
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith [hmax r hr]) (by linarith [hr.2])

lemma norm_add_smul_basis (x : Space3) (t : ℝ) (i : Fin 3) :
    ‖x + t • basis3 i‖ ^ 2 = ‖x‖ ^ 2 + 2 * x i * t + t ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right]
  simp [basis3, EuclideanSpace.inner_single_right, norm_smul]
  ring

/-- A classical subsolution of linear growth with nonpositive initial data is nonpositive. -/
lemma heat_max {σ S : ℝ} (G : ℝ → Space3 → ℝ) (G₁ L : Fin 3 → ℝ → Space3 → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hcont : ∀ R : ℝ, ContinuousOn (Function.uncurry G) (Set.Icc σ S ×ˢ Metric.closedBall (0 : Space3) R))
    (hgrow : ∀ s ∈ Set.Icc σ S, ∀ x, G s x ≤ K * (1 + ‖x‖))
    (hzero : ∀ x, G σ x ≤ 0)
    (ht : ∀ s ∈ Set.Ioo σ S, ∀ x, HasDerivAt (fun r => G r x) (∑ i : Fin 3, L i s x) s)
    (hx1 : ∀ s ∈ Set.Ioo σ S, ∀ i x t,
      HasDerivAt (fun t : ℝ => G s (x + t • basis3 i)) (G₁ i s (x + t • basis3 i)) t)
    (hx2 : ∀ s ∈ Set.Ioo σ S, ∀ i x t,
      HasDerivAt (fun t : ℝ => G₁ i s (x + t • basis3 i)) (L i s (x + t • basis3 i)) t) :
    ∀ s ∈ Set.Ioo σ S, ∀ x, G s x ≤ 0 := by
  intro s₁ hs₁ x₁
  by_contra hpos
  rw [not_le] at hpos
  obtain ⟨m, hm⟩ : ∃ m, m = G s₁ x₁ := ⟨_, rfl⟩
  rw [← hm] at hpos
  have hD : 0 < 2 * (1 + ‖x₁‖ ^ 2) * Real.exp (7 * (s₁ - σ)) := by positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = m / (2 * (1 + ‖x₁‖ ^ 2) * Real.exp (7 * (s₁ - σ))) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  let vv : ℝ × Space3 → ℝ := fun p =>
    G p.1 p.2 - ε * (1 + ‖p.2‖ ^ 2) * Real.exp (7 * (p.1 - σ))
  have hv1 : vv (s₁, x₁) = m / 2 := by
    change G s₁ x₁ - ε * (1 + ‖x₁‖ ^ 2) * Real.exp (7 * (s₁ - σ)) = m / 2
    rw [← hm, hε]
    field_simp
    ring
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * K / ε + 1 + ‖x₁‖ := ⟨_, rfl⟩
  have hKε : 0 ≤ 2 * K / ε := by positivity
  have hfar : ∀ s ∈ Set.Icc σ S, ∀ x : Space3, R ≤ ‖x‖ → vv (s, x) ≤ 0 := by
    intro s hs x hx
    have h1 := hgrow s hs x
    have h2 : 1 ≤ Real.exp (7 * (s - σ)) := Real.one_le_exp (by linarith [hs.1])
    have h3 : 2 * K ≤ ε * ‖x‖ := by
      have : 2 * K / ε ≤ ‖x‖ := by linarith [norm_nonneg x₁]
      rw [div_le_iff₀ hε0] at this
      linarith
    have h4 : 1 ≤ ‖x‖ := by linarith [norm_nonneg x₁]
    have h5 : K * (1 + ‖x‖) ≤ ε * (1 + ‖x‖ ^ 2) := by nlinarith
    have h6 : ε * (1 + ‖x‖ ^ 2) ≤ ε * (1 + ‖x‖ ^ 2) * Real.exp (7 * (s - σ)) :=
      le_mul_of_one_le_right (by positivity) h2
    change G s x - ε * (1 + ‖x‖ ^ 2) * Real.exp (7 * (s - σ)) ≤ 0
    linarith
  have hsub : Set.Icc σ s₁ ×ˢ Metric.closedBall (0 : Space3) R ⊆
      Set.Icc σ S ×ˢ Metric.closedBall (0 : Space3) R :=
    Set.prod_mono (Set.Icc_subset_Icc_right hs₁.2.le) subset_rfl
  have hvc : ContinuousOn vv (Set.Icc σ s₁ ×ˢ Metric.closedBall (0 : Space3) R) := by
    refine ContinuousOn.sub ((hcont R).mono hsub) (Continuous.continuousOn ?_)
    fun_prop
  have hmem1 : (s₁, x₁) ∈ Set.Icc σ s₁ ×ˢ Metric.closedBall (0 : Space3) R := by
    refine ⟨⟨hs₁.1.le, le_rfl⟩, ?_⟩
    rw [mem_closedBall_zero_iff]
    linarith
  obtain ⟨⟨s, x⟩, ⟨hs, hx⟩, hmax⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : Space3) R)).exists_isMaxOn ⟨_, hmem1⟩ hvc
  have hvpos : 0 < vv (s, x) := by
    have := hmax hmem1
    simp only [Set.mem_ofPred_eq, hv1] at this
    linarith
  have hsS : s ∈ Set.Icc σ S := ⟨hs.1, hs.2.trans hs₁.2.le⟩
  have hsσ : σ < s := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · exfalso
      have h1 : vv (s, x) ≤ 0 := by
        change G s x - ε * (1 + ‖x‖ ^ 2) * Real.exp (7 * (s - σ)) ≤ 0
        have h2 := hzero x
        rw [h] at h2
        have h3 : 0 ≤ ε * (1 + ‖x‖ ^ 2) * Real.exp (7 * (s - σ)) := by positivity
        linarith
      linarith
    · exact h
  have hsI : s ∈ Set.Ioo σ S := ⟨hsσ, lt_of_le_of_lt hs.2 hs₁.2⟩
  have hxR : ‖x‖ < R := by
    by_contra h
    linarith [hfar s hsS x (not_lt.1 h)]
  obtain ⟨E, hE⟩ : ∃ E, E = ε * Real.exp (7 * (s - σ)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; positivity
  have hspace : ∀ i : Fin 3, L i s x ≤ 2 * E := by
    intro i
    have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => vv (s, x + t • basis3 i))
        (G₁ i s (x + t • basis3 i) - E * (2 * x i + 2 * t)) t := by
      intro t
      have h2 : HasDerivAt (fun t : ℝ => E * (1 + (‖x‖ ^ 2 + 2 * x i * t + t ^ 2)))
          (E * (2 * x i + 2 * t)) t := by
        have h3 : HasDerivAt (fun t : ℝ => 2 * x i * t) (2 * x i) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * x i)
        have h4 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        exact (((h3.const_add (‖x‖ ^ 2)).add h4).const_add 1).const_mul E
      refine ((hx1 s hsI i x t).sub h2).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
      change G s (x + r • basis3 i) - ε * (1 + ‖x + r • basis3 i‖ ^ 2) * Real.exp (7 * (s - σ)) =
        G s (x + r • basis3 i) - E * (1 + (‖x‖ ^ 2 + 2 * x i * r + r ^ 2))
      rw [norm_add_smul_basis, hE]
      ring
    have h5 : HasDerivAt (fun t : ℝ => G₁ i s (x + t • basis3 i) - E * (2 * x i + 2 * t))
        (L i s x - 2 * E) 0 := by
      have h6 := hx2 s hsI i x 0
      rw [zero_smul, add_zero] at h6
      have h7 : HasDerivAt (fun t : ℝ => E * (2 * x i + 2 * t)) (2 * E) 0 := by
        have h8 : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
        exact ((h8.const_add (2 * x i)).const_mul E).congr_deriv (by ring)
      exact h6.sub h7
    have h9 : IsLocalMax (fun t : ℝ => vv (s, x + t • basis3 i)) 0 := by
      have hc : Continuous fun t : ℝ => ‖x + t • basis3 i‖ := by fun_prop
      have hn : ∀ᶠ t : ℝ in 𝓝 0, ‖x + t • basis3 i‖ < R :=
        hc.continuousAt.eventually_lt continuousAt_const (by simpa using hxR)
      filter_upwards [hn] with t htR
      have := hmax (show (s, x + t • basis3 i) ∈ Set.Icc σ s₁ ×ˢ Metric.closedBall (0 : Space3) R from
        ⟨hs, by rw [mem_closedBall_zero_iff]; exact htR.le⟩)
      simpa using this
    have := second_deriv_nonpos h1 h5 h9
    linarith
  have htime : 0 ≤ (∑ i : Fin 3, L i s x) - 7 * (1 + ‖x‖ ^ 2) * E := by
    have h1 : HasDerivAt (fun r : ℝ => ε * (1 + ‖x‖ ^ 2) * Real.exp (7 * (r - σ)))
        (7 * (1 + ‖x‖ ^ 2) * E) s := by
      have h2 : HasDerivAt (fun r : ℝ => 7 * (r - σ)) 7 s := by
        simpa using ((hasDerivAt_id s).sub_const σ).const_mul 7
      exact (h2.exp.const_mul (ε * (1 + ‖x‖ ^ 2))).congr_deriv (by rw [hE]; ring)
    refine deriv_nonneg_of_left_max (φ := fun r => vv (r, x)) hsσ ((ht s hsI x).sub h1) fun r hr => ?_
    exact hmax (show (r, x) ∈ Set.Icc σ s₁ ×ˢ Metric.closedBall (0 : Space3) R from
      ⟨⟨hr.1.le, hr.2.le.trans hs.2⟩, hx⟩)
  have hsum : ∑ i : Fin 3, L i s x ≤ 6 * E := by
    rw [Fin.sum_univ_three]
    linarith [hspace 0, hspace 1, hspace 2]
  nlinarith [mul_nonneg (sq_nonneg ‖x‖) hE0.le]

end NavierStokesPrevalence.HeatTests
