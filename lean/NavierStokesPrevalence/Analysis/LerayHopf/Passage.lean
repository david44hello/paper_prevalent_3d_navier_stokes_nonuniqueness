-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Analysis.LerayHopf.Weak
public import NavierStokesPrevalence.Analysis.LerayHopf.Strip
public import NavierStokesPrevalence.Analysis.LerayHopf.Limits
public import NavierStokesPrevalence.Analysis.LerayHopf.Velocity
public import NavierStokesPrevalence.Analysis.LerayHopf.Tests
public import NavierStokesPrevalence.Analysis.LerayHopf.Slices
public import NavierStokesPrevalence.Analysis.LerayHopf.Cylinder
public import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.LerayHopf

open scoped BigOperators ENNReal NNReal
open MeasureTheory Filter Topology

/-! # Passage to the limit -/

/-! ## The assumptions on the sequence -/

theorem approxSeq_of_bounds {u_seq : ℕ → ℝ → EnergySpace} {grad_seq : ℕ → ℝ → Space3 → Fin 3 → Space3} {p_seq : ℕ → ℝ → Space3 → ℝ}
    (h1 : ∀ (δ T : ℝ), 0 < δ → δ < T → ∃ K0 : ℕ, (∀ k ≥ K0, ∀ φ : EnergySpace, ContinuousOn (fun t : ℝ => inner ℝ (u_seq k t) φ) (Set.Icc δ T)) ∧
          (∀ k ≥ K0, ∀ᵐ t ∂(volume.restrict (Set.Ioo δ T)), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
              ∫ x : Space3, inner ℝ (grad_seq k t x i) (η x) = -(∫ x : Space3, inner ℝ ((u_seq k t).1 x) (partialDerivVec i η x))) ∧
          (∃ M_T : ℝ, ∀ k ≥ K0, ∀ t ∈ Set.Icc δ T, ‖u_seq k t‖ ≤ M_T) ∧ (∃ G_T : ℝ, ∀ k ≥ K0, ∀ i : Fin 3,
            MemLp (fun tx : ℝ × Space3 => grad_seq k tx.1 tx.2 i) 2 ((volume.restrict (Set.Ioo δ T)).prod (volume : Measure Space3)) ∧
            ∫ tx in (Set.Ioo δ T ×ˢ (Set.univ : Set Space3)), ‖grad_seq k tx.1 tx.2 i‖ ^ 2 ≤ G_T) ∧
          (∃ P_T : ℝ, ∀ k ≥ K0, MemLp (fun tx : ℝ × Space3 => p_seq k tx.1 tx.2) ((5 : ℝ≥0∞) / 3)
              ((volume.restrict (Set.Ioo δ T)).prod (volume : Measure Space3)) ∧
            ∫ tx in (Set.Ioo δ T ×ˢ (Set.univ : Set Space3)),
              |p_seq k tx.1 tx.2| ^ ((5 : ℝ) / 3) ≤ P_T) ∧
          (∀ η : Space3 → Space3, IsSmoothCompactVec η → ∀ ε_eq : ℝ, 0 < ε_eq → ∃ ρ_eq : ℝ, 0 < ρ_eq ∧
              ∀ k ≥ K0, ∀ s ∈ Set.Icc δ T, ∀ t ∈ Set.Icc δ T, |s - t| < ρ_eq →
                |(∫ x : Space3, inner ℝ ((u_seq k s).1 x) (η x)) - (∫ x : Space3, inner ℝ ((u_seq k t).1 x) (η x))| < ε_eq))
    (h2 : ∀ T : ℝ, 0 < T → ∃ (M0 G0 P0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < T → ∃ K0 : ℕ, ∀ k ≥ K0, (∀ t ∈ Set.Icc δ T, ‖u_seq k t‖ ≤ M0) ∧ (∀ i : Fin 3,
              ∫ tx in (Set.Ioo δ T ×ˢ (Set.univ : Set Space3)), ‖grad_seq k tx.1 tx.2 i‖ ^ 2 ≤ G0) ∧
            (∫ tx in (Set.Ioo δ T ×ˢ (Set.univ : Set Space3)),
              |p_seq k tx.1 tx.2| ^ ((5 : ℝ) / 3) ≤ P0)) : ApproxSeq u_seq grad_seq p_seq where
  cont δ T hδ hT := by
    obtain ⟨K0, hK, -⟩ := h1 δ T hδ hT
    exact eventually_atTop.2 ⟨K0, hK⟩
  wgrad δ T hδ hT := by
    obtain ⟨K0, -, hK, -⟩ := h1 δ T hδ hT
    exact eventually_atTop.2 ⟨K0, hK⟩
  bdd T hT := by
    obtain ⟨M0, G0, P0, hh⟩ := h2 T hT
    refine ⟨M0, fun δ hδ hδT => ?_⟩
    obtain ⟨K0, hK⟩ := hh δ hδ hδT
    exact eventually_atTop.2 ⟨K0, fun k hk => (hK k hk).1⟩
  grad i T hT := by
    obtain ⟨M0, G0, P0, hh⟩ := h2 T hT
    refine ⟨ENNReal.ofReal G0, ENNReal.ofReal_ne_top, fun δ hδ hδT => ?_⟩
    obtain ⟨K0, hK⟩ := hh δ hδ hδT
    obtain ⟨K1, -, -, -, ⟨G_T, hK1⟩, -⟩ := h1 δ T hδ hδT
    filter_upwards [eventually_ge_atTop K0, eventually_ge_atTop K1] with k hk hk1
    have m : MemLp (fun tx : ℝ × Space3 => grad_seq k tx.1 tx.2 i) 2 (strip δ T) := (hK1 k hk1 i).1
    have b := (hK k hk).2.1 i
    rw [← strip_eq] at b
    refine ⟨m, ?_⟩
    have i3 : Integrable (fun tx : ℝ × Space3 => ‖grad_seq k tx.1 tx.2 i‖ ^ (2 : ℝ)) (strip δ T) := by
      simpa only [Real.rpow_two] using integrable_sq m
    rw [ENNReal.toReal_ofNat, ← ofReal_integral_rpow (by norm_num) i3]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa only [Real.rpow_two] using b
  pres T hT := by
    obtain ⟨M0, G0, P0, hh⟩ := h2 T hT
    refine ⟨ENNReal.ofReal P0, ENNReal.ofReal_ne_top, fun δ hδ hδT => ?_⟩
    obtain ⟨K0, hK⟩ := hh δ hδ hδT
    obtain ⟨K1, -, -, -, -, ⟨P_T, hK1⟩, -⟩ := h1 δ T hδ hδT
    filter_upwards [eventually_ge_atTop K0, eventually_ge_atTop K1] with k hk hk1
    have m : MemLp (fun tx : ℝ × Space3 => p_seq k tx.1 tx.2) ((5 : ℝ≥0∞) / 3) (strip δ T) := (hK1 k hk1).1
    have b := (hK k hk).2.2
    rw [← strip_eq] at b
    refine ⟨m, ?_⟩
    have i3 : Integrable (fun tx : ℝ × Space3 => ‖p_seq k tx.1 tx.2‖ ^ ((5 : ℝ) / 3)) (strip δ T) := integrable_five_thirds m
    rw [toReal_five_thirds, ← ofReal_integral_rpow (by norm_num) i3]
    exact ENNReal.ofReal_le_ofReal b
  equi δ T hδ hT := by
    obtain ⟨K0, -, -, -, -, -, hK⟩ := h1 δ T hδ hT
    exact ⟨K0, hK⟩

/-! ## Weak limits of the gradients and of the pressures -/

lemma weaklyCompactBound_two : WeaklyCompactBound Space3 2 2 := fun f C hf hC => exists_weak_subseq_two f C hf hC

lemma weaklyCompactBound_five_thirds : WeaklyCompactBound ℝ ((5 : ℝ≥0∞) / 3) ((5 : ℝ≥0∞) / 2) := fun f C hf hC =>
  exists_weak_subseq_five_thirds f C hf hC

variable {u : ℕ → ℝ → EnergySpace} {g : ℕ → ℝ → Space3 → Fin 3 → Space3} {p : ℕ → ℝ → Space3 → ℝ} {u₀ : ℝ → EnergySpace}

theorem exists_gradient_limit (h : ApproxSeq u g p) : ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∃ G₀ : Fin 3 → ℝ × Space3 → Space3,
    (∀ i, ∀ T : ℝ, 0 < T → MemLp (G₀ i) 2 (strip 0 T)) ∧
    ∀ i, ∀ δ T : ℝ, 0 < δ → δ < T → ∀ φ : ℝ × Space3 → Space3, MemLp φ 2 (strip δ T) →
      Tendsto (fun k => ∫ x, inner ℝ (g (sub k) x.1 x.2 i) (φ x) ∂(strip δ T)) atTop (𝓝 (∫ x, inner ℝ (G₀ i x) (φ x) ∂(strip δ T))) := by
  have key : ∀ i : Fin 3, ∀ s : ℕ → ℕ, StrictMono s → ∃ s' : ℕ → ℕ, StrictMono s' ∧ ∃ F : ℝ × Space3 → Space3,
      (∀ T : ℝ, 0 < T → MemLp F 2 (strip 0 T)) ∧ ∀ δ T : ℝ, 0 < δ → δ < T → ∀ φ : ℝ × Space3 → Space3, MemLp φ 2 (strip δ T) →
        Tendsto (fun k => ∫ x, inner ℝ (g (s (s' k)) x.1 x.2 i) (φ x) ∂(strip δ T)) atTop (𝓝 (∫ x, inner ℝ (F x) (φ x) ∂(strip δ T))) :=
    fun i s hs => exists_strip_limit (by simp) (by simp) weaklyCompactBound_two (fun k z => g (s k) z.1 z.2 i) ((h.comp hs).grad i)
  obtain ⟨a, ha, A, hA, hA'⟩ := key 0 id strictMono_id
  obtain ⟨b, hb, B, hB, hB'⟩ := key 1 a ha
  obtain ⟨c, hc, C, hC, hC'⟩ := key 2 (a ∘ b) (ha.comp hb)
  refine ⟨a ∘ b ∘ c, ha.comp (hb.comp hc), ![A, B, C], fun i => ?_, fun i δ T hδ hT φ hφ => ?_⟩
  · fin_cases i
    · exact hA
    · exact hB
    · exact hC
  · fin_cases i
    · exact (hA' δ T hδ hT φ hφ).comp (hb.comp hc).tendsto_atTop
    · exact (hB' δ T hδ hT φ hφ).comp hc.tendsto_atTop
    · exact hC' δ T hδ hT φ hφ

theorem exists_pressure_limit (h : ApproxSeq u g p) : ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∃ P₀ : ℝ × Space3 → ℝ,
    (∀ T : ℝ, 0 < T → MemLp P₀ ((5 : ℝ≥0∞) / 3) (strip 0 T)) ∧
    ∀ δ T : ℝ, 0 < δ → δ < T → ∀ φ : ℝ × Space3 → ℝ, MemLp φ ((5 : ℝ≥0∞) / 2) (strip δ T) →
      Tendsto (fun k => ∫ x, inner ℝ (p (sub k) x.1 x.2) (φ x) ∂(strip δ T)) atTop (𝓝 (∫ x, inner ℝ (P₀ x) (φ x) ∂(strip δ T))) :=
  exists_strip_limit five_thirds_ne_zero five_thirds_ne_top weaklyCompactBound_five_thirds (fun k z => p k z.1 z.2) h.pres

/-! ## The equation -/

theorem distributionalNS_limit (h : ApproxSeq u g p)
    (hlim : ∀ t : ℝ, 0 < t → ∀ φ : L2Field, Tendsto (fun k => inner ℝ (u k t).1 φ) atTop (𝓝 (inner ℝ (u₀ t).1 φ)))
    {G₀ : Fin 3 → ℝ × Space3 → Space3} (hG₀ : ∀ i, ∀ T : ℝ, 0 < T → MemLp (G₀ i) 2 (strip 0 T))
    (hw : ∀ i, ∀ δ T : ℝ, 0 < δ → δ < T → ∀ φ : ℝ × Space3 → Space3, MemLp φ 2 (strip δ T) →
      Tendsto (fun k => ∫ x, inner ℝ (g k x.1 x.2 i) (φ x) ∂(strip δ T)) atTop (𝓝 (∫ x, inner ℝ (G₀ i x) (φ x) ∂(strip δ T))))
    {P₀ : ℝ × Space3 → ℝ} (hP₀ : ∀ T : ℝ, 0 < T → MemLp P₀ ((5 : ℝ≥0∞) / 3) (strip 0 T))
    (hPw : ∀ δ T : ℝ, 0 < δ → δ < T → ∀ φ : ℝ × Space3 → ℝ, MemLp φ ((5 : ℝ≥0∞) / 2) (strip δ T) →
      Tendsto (fun k => ∫ x, inner ℝ (p k x.1 x.2) (φ x) ∂(strip δ T)) atTop (𝓝 (∫ x, inner ℝ (P₀ x) (φ x) ∂(strip δ T))))
    (h3 : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3) →
        Filter.Tendsto (fun k =>
          ∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3, (-inner ℝ ((u k t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
              - ∑ i : Fin 3, ∑ m : Fin 3, outerProd ((u k t).1 x) ((u k t).1 x) i m * partialDerivScalar m (fun y => η (t, y) i) x
              - p k t x * divVec (fun y => η (t, y)) x)) Filter.atTop (nhds 0)) :
    SatisfiesDistributionalNS u₀ fun t x => P₀ (t, x) := by
  intro η h1 h2 hsupp
  have hSc : IsClosed (tsupport η) := isClosed_tsupport η
  have hη : SmoothOff (tsupport η) η := ⟨h1, fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
  obtain ⟨a, b, R, ha, hab, hR, hcyl⟩ := exists_cylinder (S := tsupport η) h2 hsupp
  obtain ⟨V, V₀, K, KP, D⟩ := exists_cylinderData h hlim hG₀ hw hP₀ hPw ha hab hR
  obtain ⟨ζ, vζ, eζ⟩ : ∃ ζ : ℝ × Space3 → Space3, VanishesOff (tsupport η) ζ ∧
      ∀ t x, timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x = ζ (t, x) :=
    ⟨_, (vanishesOff_time hSc hη).add (vanishesOff_laplacianVec hSc hη), fun _ _ => rfl⟩
  obtain ⟨ψ, vψ, eψ⟩ : ∃ ψ : Fin 3 → Fin 3 → ℝ × Space3 → ℝ, (∀ i m, VanishesOff (tsupport η) (ψ i m)) ∧
      ∀ i m t x, partialDerivScalar m (fun y => η (t, y) i) x = ψ i m (t, x) :=
    ⟨fun i m z => partialDerivScalar m (fun y => η (z.1, y) i) z.2, fun i m => (vanishesOff_partial hSc (hη.coord i) m).vanishesOff,
      fun _ _ _ _ => rfl⟩
  obtain ⟨χ, vχ, eχ⟩ : ∃ χ : ℝ × Space3 → ℝ, VanishesOff (tsupport η) χ ∧ ∀ t x, divVec (fun y => η (t, y)) x = χ (t, x) :=
    ⟨_, vanishesOff_div hSc hη, fun _ _ => rfl⟩
  obtain ⟨M1, hM1, bζ⟩ := vζ.bounded h2
  choose M2 hM2 bψ using fun i m => (vψ i m).bounded h2
  obtain ⟨M3, hM3, bχ⟩ := vχ.bounded h2
  have hsum : ∀ i m, M2 i m ≤ ∑ i, ∑ m, M2 i m := fun i m =>
    (Finset.single_le_sum (f := fun m => M2 i m) (fun m _ => hM2 i m) (Finset.mem_univ m)).trans
      (Finset.single_le_sum (f := fun i => ∑ m, M2 i m) (fun i _ => Finset.sum_nonneg fun m _ => hM2 i m) (Finset.mem_univ i))
  have hS0 : 0 ≤ ∑ i, ∑ m, M2 i m := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun m _ => hM2 i m
  set M : ℝ := M1 + (∑ i, ∑ m, M2 i m) + M3 with hM
  have hM0 : 0 ≤ M := by positivity
  have bζ' : ∀ z, ‖ζ z‖ ≤ M := fun z => (bζ z).trans (by linarith)
  have bψ' : ∀ i m z, |ψ i m z| ≤ M := fun i m z => (bψ i m z).trans (by linarith [hsum i m])
  have bχ' : ∀ z, |χ z| ≤ M := fun z => (bχ z).trans (by linarith)
  have mζ : AEStronglyMeasurable ζ (cyl a b R) := vζ.1.aestronglyMeasurable
  have mψ : ∀ i m, AEStronglyMeasurable (ψ i m) (cyl a b R) := fun i m => (vψ i m).1.aestronglyMeasurable
  have mχ : AEStronglyMeasurable χ (cyl a b R) := vχ.1.aestronglyMeasurable
  have hred : ∀ (w : ℝ → EnergySpace) (q : ℝ → Space3 → ℝ) (W : ℝ → Space3 → Space3), (∀ t ∈ Set.Icc a b, W t =ᵐ[volume] ((w t).1 : Space3 → Space3)) →
      MemLp (fun z : ℝ × Space3 => W z.1 z.2) 2 (cyl a b R) → MemLp (fun z : ℝ × Space3 => q z.1 z.2) ((5 : ℝ≥0∞) / 3) (cyl a b R) →
      ∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3, (-inner ℝ ((w t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
        - ∑ i : Fin 3, ∑ m : Fin 3, outerProd ((w t).1 x) ((w t).1 x) i m * partialDerivScalar m (fun y => η (t, y) i) x
        - q t x * divVec (fun y => η (t, y)) x) = ∫ z, nsTerm (fun z => W z.1 z.2) ζ ψ (fun z => q z.1 z.2) χ z ∂(cyl a b R) := by
    intro w q W hW mW mq
    simp only [eζ, eψ, eχ]
    have hi := (integral_nsTerm mW mq mζ bζ' mψ bψ' mχ bχ').1
    refine integral_reduce ha _ (fun t x htx => ?_) (fun t ht => ?_) hi
    · have hz : (t, x) ∉ tsupport η := fun hz => htx (hcyl hz)
      simp only [vζ.2 _ hz, (vψ _ _).2 _ hz, vχ.2 _ hz, inner_zero_right, mul_zero, Finset.sum_const_zero, neg_zero, sub_zero]
    · filter_upwards [hW t (Set.Ioo_subset_Icc_self ht)] with x hx
      simp only [nsTerm, hx, outerProd]
  have l1 := tendsto_nsTerm D.strong (D.pres.mono fun k hk => hk.1) D.pres₀ D.presw hM0 mζ bζ' mψ bψ' mχ bχ'
  rw [hred u₀ (fun t x => P₀ (t, x)) V₀ D.ver₀ D.strong.mem₀.1 D.pres₀]
  refine tendsto_nhds_unique l1 ((h3 η h1 h2 hsupp).congr' ?_)
  filter_upwards [D.ver, D.strong.mem, D.pres] with k k1 k2 k3
  exact hred (u k) (p k) (V k) k1 k2.1 k3.1

/-! ## The local energy inequality -/

theorem localEnergy_limit (h : ApproxSeq u g p)
    (hlim : ∀ t : ℝ, 0 < t → ∀ φ : L2Field, Tendsto (fun k => inner ℝ (u k t).1 φ) atTop (𝓝 (inner ℝ (u₀ t).1 φ)))
    {G₀ : Fin 3 → ℝ × Space3 → Space3} (hG₀ : ∀ i, ∀ T : ℝ, 0 < T → MemLp (G₀ i) 2 (strip 0 T))
    (hw : ∀ i, ∀ δ T : ℝ, 0 < δ → δ < T → ∀ φ : ℝ × Space3 → Space3, MemLp φ 2 (strip δ T) →
      Tendsto (fun k => ∫ x, inner ℝ (g k x.1 x.2 i) (φ x) ∂(strip δ T)) atTop (𝓝 (∫ x, inner ℝ (G₀ i x) (φ x) ∂(strip δ T))))
    {P₀ : ℝ × Space3 → ℝ} (hP₀ : ∀ T : ℝ, 0 < T → MemLp P₀ ((5 : ℝ≥0∞) / 3) (strip 0 T))
    (hPw : ∀ δ T : ℝ, 0 < δ → δ < T → ∀ φ : ℝ × Space3 → ℝ, MemLp φ ((5 : ℝ≥0∞) / 2) (strip δ T) →
      Tendsto (fun k => ∫ x, inner ℝ (p k x.1 x.2) (φ x) ∂(strip δ T)) atTop (𝓝 (∫ x, inner ℝ (P₀ x) (φ x) ∂(strip δ T))))
    (h4 : ∀ φ : ℝ × Space3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3) →
        (∀ t : ℝ, 0 < t → ∀ x : Space3, 0 ≤ φ (t, x)) → ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3,
            (-(1 / 2 : ℝ) * ‖(u k t).1 x‖ ^ 2 * (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
              + gradNormSq (g k) t x * φ (t, x) - ((1 / 2 : ℝ) * ‖(u k t).1 x‖ ^ 2 + p k t x) *
                  inner ℝ ((u k t).1 x) (gradScalar (fun y => φ (t, y)) x)) ≤ δ) :
    SatisfiesLocalEnergyInequalityPos u₀ (fun t x i => G₀ i (t, x)) fun t x => P₀ (t, x) := by
  intro φ h1 h2 hsupp hpos
  have hSc : IsClosed (tsupport φ) := isClosed_tsupport φ
  have hφ : SmoothOff (tsupport φ) φ := ⟨h1, fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
  obtain ⟨a, b, R, ha, hab, hR, hcyl⟩ := exists_cylinder (S := tsupport φ) h2 hsupp
  obtain ⟨V, V₀, K, KP, D⟩ := exists_cylinderData h hlim hG₀ hw hP₀ hPw ha hab hR
  obtain ⟨ψ, vψ, eψ⟩ : ∃ ψ : ℝ × Space3 → ℝ, VanishesOff (tsupport φ) ψ ∧
      ∀ t x, timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x = ψ (t, x) :=
    ⟨_, (vanishesOff_time hSc hφ).add (vanishesOff_laplacian hSc hφ), fun _ _ => rfl⟩
  obtain ⟨ζ, vζ, eζ⟩ : ∃ ζ : ℝ × Space3 → Space3, VanishesOff (tsupport φ) ζ ∧ ∀ t x, gradScalar (fun y => φ (t, y)) x = ζ (t, x) :=
    ⟨_, vanishesOff_grad hSc hφ, fun _ _ => rfl⟩
  have vφ : VanishesOff (tsupport φ) φ := hφ.vanishesOff
  obtain ⟨M1, hM1, bζ⟩ := vζ.bounded h2
  obtain ⟨M2, hM2, bψ⟩ := vψ.bounded h2
  obtain ⟨M3, hM3, bφ⟩ := vφ.bounded h2
  set M : ℝ := M1 + M2 + M3 with hM
  have hM0 : 0 ≤ M := by positivity
  have bζ' : ∀ z, ‖ζ z‖ ≤ M := fun z => (bζ z).trans (by linarith)
  have bψ' : ∀ z, |ψ z| ≤ M := fun z => (bψ z).trans (by linarith)
  have bφ' : ∀ z, |φ z| ≤ M := fun z => (bφ z).trans (by linarith)
  have mζ : AEStronglyMeasurable ζ (cyl a b R) := vζ.1.aestronglyMeasurable
  have mψ : AEStronglyMeasurable ψ (cyl a b R) := vψ.1.aestronglyMeasurable
  have mφ : AEStronglyMeasurable φ (cyl a b R) := vφ.1.aestronglyMeasurable
  have hφ0 : ∀ᵐ z ∂(cyl a b R), 0 ≤ φ z := by
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ tsupport φ
    · exact hpos z.1 (hsupp hz).1 z.2
    · exact (vφ.2 z hz).ge
  have hred : ∀ (w : ℝ → EnergySpace) (Γ : ℝ → Space3 → Fin 3 → Space3) (q : ℝ → Space3 → ℝ) (W : ℝ → Space3 → Space3),
      (∀ t ∈ Set.Icc a b, W t =ᵐ[volume] ((w t).1 : Space3 → Space3)) →
      MemLp (fun z : ℝ × Space3 => W z.1 z.2) 2 (cyl a b R) → MemLp (fun z : ℝ × Space3 => W z.1 z.2) ((10 : ℝ≥0∞) / 3) (cyl a b R) →
      (∀ i, MemLp (fun z : ℝ × Space3 => Γ z.1 z.2 i) 2 (cyl a b R)) → MemLp (fun z : ℝ × Space3 => q z.1 z.2) ((5 : ℝ≥0∞) / 3) (cyl a b R) →
      ∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3, (-(1 / 2 : ℝ) * ‖(w t).1 x‖ ^ 2 * (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
              + gradNormSq Γ t x * φ (t, x) - ((1 / 2 : ℝ) * ‖(w t).1 x‖ ^ 2 + q t x) *
                  inner ℝ ((w t).1 x) (gradScalar (fun y => φ (t, y)) x))
        = ∫ z, leiTerm (fun z => W z.1 z.2) ζ (fun i z => Γ z.1 z.2 i) (fun z => q z.1 z.2) ψ φ z ∂(cyl a b R) := by
    intro w Γ q W hW mW mW' mΓ mq
    simp only [eζ, eψ]
    have hi := (integral_leiTerm mW mW' mΓ mq mζ bζ' mψ bψ' mφ bφ').1
    refine integral_reduce ha _ (fun t x htx => ?_) (fun t ht => ?_) hi
    · have hz : (t, x) ∉ tsupport φ := fun hz => htx (hcyl hz)
      simp only [vψ.2 _ hz, vζ.2 _ hz, vφ.2 _ hz, inner_zero_right, mul_zero, add_zero, sub_zero]
    · filter_upwards [hW t (Set.Ioo_subset_Icc_self ht)] with x hx
      simp only [leiTerm, hx, gradNormSq]
  rw [hred u₀ (fun t x i => G₀ i (t, x)) (fun t x => P₀ (t, x)) V₀ D.ver₀ D.strong.mem₀.1 D.strong.mem₀.2 D.grad₀ D.pres₀]
  refine leiTerm_limit D.strong D.pres D.pres₀ D.presw D.grad D.grad₀ D.gradw hM0 mζ bζ' mψ bψ' mφ bφ' hφ0 fun e he => ?_
  filter_upwards [D.ver, D.strong.mem, D.pres, D.grad, h4 φ h1 h2 hsupp hpos e he] with k k1 k2 k3 k4 k5
  rw [← hred (u k) (g k) (p k) (V k) k1 k2.1 k2.2 k4 k3.1]
  exact k5

end NavierStokesPrevalence.LerayHopf
