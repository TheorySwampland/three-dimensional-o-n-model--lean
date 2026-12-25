module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Quiet.Tail
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Segment.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Prune.Test

/-! The posterior means of finitely many coordinates are quiet on a short segment, up to an
exponentially small probability. See the end of non-gaussianity/positive/prune.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {V Ω I : Type} {p : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [Fintype I]
  {K a b : ℕ} {P : Protocol V K} {q : V → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {κ : Ω → Measure Ω} {U : I → Ω → ℝ} {α L : ℝ} {n : ℕ}

theorem mean_mono (hq : Regular q μ) {X Y : Record K → ℝ} (h : ∀ ξ, X ξ ≤ Y ξ) :
    P.mean q μ X ≤ P.mean q μ Y := by
  let ξ₀ : Record K := fun _ => true
  rw [Protocol.mean, Protocol.mean, P.total_eq hq _ ξ₀, P.total_eq hq _ ξ₀]
  exact P.cond_mono hq (fun _ => integrable_const _) (fun _ => integrable_const _) fun ξ _ => h ξ

theorem mean_sum_add (hq : Regular q μ) (X Y : I → Record K → ℝ) :
    P.mean q μ (fun ξ => ∑ i, (X i ξ + Y i ξ)) = ∑ i, (P.mean q μ (X i) + P.mean q μ (Y i)) := by
  let ξ₀ : Record K := fun _ => true
  simp only [Protocol.mean, P.total_eq hq _ ξ₀]
  rw [P.cond_sum (Φ := fun i ξ _ => X i ξ + Y i ξ) hq _ fun _ _ _ => integrable_const _]
  exact Finset.sum_congr rfl fun i _ =>
    P.cond_add hq (fun _ => integrable_const _) fun _ => integrable_const _

open scoped Classical in
/-- The probability that a segment is not quiet. -/
theorem quiet_lost : ∃ C ≥ (1:ℝ), ∀ {V Ω I : Type} [MeasurableSpace Ω] [Fintype I] {K : ℕ}
    (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ], Regular q μ →
      ∀ (a b : ℕ), a ≤ b → b ≤ K → ∀ (U : I → Ω → ℝ), (∀ i, Tame (U i)) → ∀ (α ϑ t L : ℝ) (n : ℕ),
        0 < α → 0 < ϑ → 0 < t → 1 ≤ n → Fintype.card I * t ^ 2 ≤ 1 →
          Fintype.card I * (12 * α ^ 2 * n ^ 2) ≤ L →
            (∀ i, ∫ ω, Real.exp (|U i ω| / α) ∂μ ≤ 4) →
              (∀ i l, a ≤ l → l ≤ b → ∀ ξ, P.cond q μ l (fun ξ _ =>
                (P.cond q μ b (fun _ => U i) ξ - P.cond q μ l (fun _ => U i) ξ) ^ 2) ξ ≤
                  ϑ * P.cond q μ l (fun _ ω => U i ω ^ 2) ξ) →
                (P.mean q μ fun ξ => if Quiet P q μ U a b L ξ then 0 else 1) ≤
                  Fintype.card I * (8 * Real.exp (-n) +
                    C * Real.exp (-(t / (C * Real.sqrt (ϑ * (12 * α ^ 2 * n ^ 2)))))) := by
  obtain ⟨C, hC, H⟩ := segment_tail
  refine ⟨C, hC, fun {V Ω I} _ _ {K} P q μ _ hq a b hab hb U hU α ϑ t L n hα hϑ ht hn hI hL hX
    hϑ' => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set Λ := 12 * α ^ 2 * (n:ℝ) ^ 2 with hΛ
  have hΛ0 : 0 < Λ := by positivity
  let X (i : I) (ξ : Record K) : ℝ := if ∃ l, a ≤ l ∧ l ≤ b ∧
    t < |P.cond q μ l (fun _ => U i) ξ - P.cond q μ a (fun _ => U i) ξ| then 1 else 0
  let Y (i : I) (ξ : Record K) : ℝ :=
    if ∃ l ≤ K, Λ ≤ P.cond q μ l (fun _ ω => U i ω ^ 2) ξ then 1 else 0
  have hX0 (i : I) (ξ : Record K) : 0 ≤ X i ξ := by
    simp only [X]
    split_ifs <;> norm_num
  have hY0 (i : I) (ξ : Record K) : 0 ≤ Y i ξ := by
    simp only [Y]
    split_ifs <;> norm_num
  have h1 (ξ : Record K) : (if Quiet P q μ U a b L ξ then (0:ℝ) else 1) ≤
      ∑ i, (X i ξ + Y i ξ) := by
    have h0 : ∀ i ∈ univ, 0 ≤ X i ξ + Y i ξ := fun i _ => add_nonneg (hX0 i ξ) (hY0 i ξ)
    split_ifs with h2
    · exact Finset.sum_nonneg h0
    by_contra h3
    push Not at h3
    have h4 (i : I) : X i ξ + Y i ξ < 1 := (Finset.single_le_sum h0 (mem_univ i)).trans_lt h3
    refine h2 ⟨fun l hl hl' => ?_, ?_⟩
    · refine le_trans (Finset.sum_le_sum (g := fun _ => t ^ 2) fun i _ => ?_) (by simpa using hI)
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) (not_lt.mp fun h5 => ?_) 2
      have h6 : X i ξ = 1 := ite_eq_left ⟨l, hl, hl', h5⟩
      linarith [h4 i, hY0 i ξ]
    · refine le_trans (Finset.sum_le_sum (g := fun _ => Λ) fun i _ => ?_) (by simpa using hL)
      refine not_lt.mp fun h5 => ?_
      have h6 := P.cond_mul_sq_le (k := a) (ξ := ξ) (Φ := fun _ => U i) (Ψ := fun _ _ => 1) hq
        (fun _ => (tame_pow (hU i) 2).integrable) (fun _ => integrable_const _)
          fun _ => (hU i).integrable.mul_const 1
      simp only [mul_one, one_pow, P.cond_const hq] at h6
      have h7 : Y i ξ = 1 := ite_eq_left ⟨a, hab.trans hb, h5.le.trans h6⟩
      linarith [h4 i, hX0 i ξ]
  refine (mean_mono hq h1).trans ?_
  rw [mean_sum_add hq]
  refine (Finset.sum_le_sum fun i _ => ?_).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have h2 := square_tail (P := P) hq (hU i) hα hn (hX i)
  have h3 := H P q μ hq a b hab hb (U i) ((hU i).memLp 2) ϑ Λ t hϑ hΛ0 ht (hϑ' i)
  have h4 : (P.mean q μ fun ξ => if ∃ l, a ≤ l ∧ l ≤ b ∧
      Λ < P.cond q μ l (fun _ ω => U i ω ^ 2) ξ then (1:ℝ) else 0) ≤ P.mean q μ (Y i) := by
    refine mean_mono hq fun ξ => ?_
    by_cases h5 : ∃ l, a ≤ l ∧ l ≤ b ∧ Λ < P.cond q μ l (fun _ ω => U i ω ^ 2) ξ
    · obtain ⟨l, h6, h7, h8⟩ := h5
      have h9 : Y i ξ = 1 := ite_eq_left ⟨l, h7.trans hb, h8.le⟩
      rw [ite_eq_left ⟨l, h6, h7, h8⟩, h9]
    · rw [ite_eq_right h5]
      exact hY0 i ξ
  change P.mean q μ (X i) ≤ _ at h3
  change P.mean q μ (Y i) ≤ _ at h2
  linarith

open scoped Classical in
/-- The probability that the second moment given the past is large. -/
theorem past_lost (hP : Past p μ κ) (hU : ∀ i, Tame (U i)) (hα : 0 < α) (hn : 1 ≤ n)
    (hL : Fintype.card I * (12 * α ^ 2 * n ^ 2) ≤ L)
    (h : ∀ i, ∫ ω, Real.exp (|U i ω| / α) ∂μ ≤ 4) :
    ∫ ω, (if ∫ ω', ∑ i, U i ω' ^ 2 ∂κ ω ≤ L then (0:ℝ) else 1) ∂μ ≤
      Fintype.card I * (4 * Real.exp (-n)) := by
  set Λ := 12 * α ^ 2 * (n:ℝ) ^ 2
  have m (i : I) : Measurable fun ω => ∫ ω', U i ω' ^ 2 ∂κ ω := (hP.tame (tame_pow (hU i) 2)).1
  have t (i : I) : Tame fun ω => if Λ ≤ ∫ ω', U i ω' ^ 2 ∂κ ω then (1:ℝ) else 0 :=
    ⟨Measurable.ite (measurableSet_le measurable_const (m i)) measurable_const measurable_const, 1,
      fun ω => by
        dsimp only
        split_ifs <;> simp⟩
  have m0 : Measurable fun ω => ∫ ω', ∑ i, U i ω' ^ 2 ∂κ ω :=
    (hP.tame (tame_sum univ fun i _ => tame_pow (hU i) 2)).1
  have t0 : Tame fun ω => if ∫ ω', ∑ i, U i ω' ^ 2 ∂κ ω ≤ L then (0:ℝ) else 1 :=
    ⟨Measurable.ite (measurableSet_le m0 measurable_const) measurable_const measurable_const, 1,
      fun ω => by
        dsimp only
        split_ifs <;> simp⟩
  have h1 := integral_mono (μ := μ) t0.integrable (tame_sum univ fun i _ => t i).integrable
    fun ω => by
      have := hP.prob ω
      have h0 : ∀ i ∈ univ, 0 ≤ if Λ ≤ ∫ ω', U i ω' ^ 2 ∂κ ω then (1:ℝ) else 0 := fun i _ => by
        split_ifs <;> norm_num
      dsimp only
      split_ifs with h2
      · exact Finset.sum_nonneg h0
      by_contra h3
      push Not at h3
      refine h2 ?_
      rw [integral_finsetSum _ fun i _ => (tame_pow (hU i) 2).integrable]
      refine le_trans (Finset.sum_le_sum (g := fun _ => Λ) fun i _ => ?_) (by simpa using hL)
      refine not_lt.mp fun h4 => ?_
      have h5 := (Finset.single_le_sum h0 (mem_univ i)).trans_lt h3
      rw [ite_eq_left h4.le] at h5
      exact lt_irrefl _ h5
  refine h1.trans ?_
  rw [integral_finsetSum _ fun i _ => (t i).integrable]
  refine (Finset.sum_le_sum fun i _ => square_past hP (hU i) hα hn (h i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
