module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Segment.Stop

/-! On a segment of steps with a small clock the posterior means of a function of the
configuration change little, up to an exponentially small probability. See the section on
short segments in non-gaussianity/positive/prune.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {V Ω : Type} {K k₁ k₂ : ℕ} [MeasurableSpace Ω] {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → ℝ} {Λ β : ℝ}

/-- The stopped changes are bounded martingale differences. -/
theorem calmed_bounded (hq : Regular q μ) (hF : MemLp F 2 μ) (hβ : 0 ≤ β)
    (h : Brief (prior P q μ) (calmed P q μ F k₁ k₂ Λ (P.loss q μ F F)) (β ^ 2)) :
    Bounded (prior P q μ) (calmed P q μ F k₁ k₂ Λ (change P q μ F))
      (calmed P q μ F k₁ k₂ Λ (P.loss q μ F F)) (2 * β) := by
  have hd := P.cond_difference (μ := μ) hq fun _ => F
  have hk (i : Fin K) : Known i.val (calmed P q μ F k₁ k₂ Λ (P.loss q μ F F) i) :=
    known_calmed le_rfl (P.known_loss i)
  have h0 (i : Fin K) (ξ : Record K) : 0 ≤ calmed P q μ F k₁ k₂ Λ (P.loss q μ F F) i ξ := by
    unfold calmed
    split_ifs
    · exact loss_self_nonneg hq i ξ
    · exact le_rfl
  refine ⟨prior_nonneg hq, ⟨fun i => known_calmed i.val.le_succ (hd.known i), fun i ξ => ?_⟩,
    fun i ξ => ?_, hk, h0, fun i ξ => ?_⟩
  · by_cases hc : Calm P q μ F k₁ k₂ Λ i.val ξ
    · rw [Finset.sum_congr rfl fun ξ' h' => by rw [(calmed_block _ i h').1 hc]]
      exact hd.centred i ξ
    · exact Finset.sum_eq_zero fun ξ' h' => by rw [(calmed_block _ i h').2 hc, smul_zero]
  · have h1 : calmed P q μ F k₁ k₂ Λ (P.loss q μ F F) i ξ ≤ β ^ 2 := by
      refine le_of_mul_le_mul_right ?_ (sum_prior_pos (P := P) hq i.val ξ)
      refine le_trans ?_ (h i.val i.isLt.le ξ)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ξ' h' => ?_
      rw [hk i ξ ξ' (mem_block.mp h'), mul_comm, rest_eq]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => h0 j ξ')
        (mem_filter.mpr ⟨mem_univ i, le_rfl⟩)) (prior_nonneg hq ξ')
    have h2 : calmed P q μ F k₁ k₂ Λ (change P q μ F) i ξ ^ 2 ≤
        4 * calmed P q μ F k₁ k₂ Λ (P.loss q μ F F) i ξ := by
      unfold calmed
      split_ifs
      · exact change_sq_le hq (hF.integrable one_le_two) i ξ
      · norm_num
    exact abs_le_of_sq_le_sq (by linarith) (by positivity)
  · by_cases hc : Calm P q μ F k₁ k₂ Λ i.val ξ
    · refine (Finset.sum_congr rfl fun ξ' h' => ?_).trans_le
        ((sum_change_sq (P := P) hq hF i ξ).trans_le (Finset.sum_congr rfl fun ξ' h' => ?_).le)
      · rw [(calmed_block _ i h').1 hc]
      · rw [(calmed_block _ i h').1 hc]
    · refine Finset.sum_le_sum fun ξ' h' => ?_
      rw [(calmed_block _ i h').2 hc, (calmed_block _ i h').2 hc]
      norm_num

open scoped Classical in
/-- On a segment with a small clock the posterior means change little. -/
theorem segment_tail : ∃ C ≥ (1:ℝ), ∀ {V Ω : Type} [MeasurableSpace Ω] {K : ℕ}
    (P : Report.Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ],
    Report.Regular q μ → ∀ (k₁ k₂ : ℕ), k₁ ≤ k₂ → k₂ ≤ K → ∀ (F : Ω → ℝ), MemLp F 2 μ →
    ∀ (u Λ t : ℝ), 0 < u → 0 < Λ → 0 < t →
    (∀ l, k₁ ≤ l → l ≤ k₂ → ∀ ξ, P.cond q μ l (fun ξ _ =>
      (P.cond q μ k₂ (fun _ => F) ξ - P.cond q μ l (fun _ => F) ξ)^2) ξ ≤
        u * P.cond q μ l (fun _ ω => F ω^2) ξ) →
    P.mean q μ (fun ξ => if ∃ l, k₁ ≤ l ∧ l ≤ k₂ ∧
      t < |P.cond q μ l (fun _ => F) ξ - P.cond q μ k₁ (fun _ => F) ξ| then 1 else 0) ≤
    P.mean q μ (fun ξ => if ∃ l, k₁ ≤ l ∧ l ≤ k₂ ∧
      Λ < P.cond q μ l (fun _ ω => F ω^2) ξ then 1 else 0) +
        C * Real.exp (-(t / (C * Real.sqrt (u * Λ)))) := by
  refine ⟨4, by norm_num, fun {V Ω} _ {K} P q μ _ hq k₁ k₂ _ h₂ F hF u Λ t hu hΛ _ h => ?_⟩
  have hβ : 0 < Real.sqrt (u * Λ) := Real.sqrt_pos.mpr (mul_pos hu hΛ)
  have h1 := calmed_brief hq hF h₂ hu.le hΛ.le h
  rw [← Real.sq_sqrt (mul_pos hu hΛ).le] at h1
  set β := Real.sqrt (u * Λ)
  have h3 := calmed_bounded hq hF hβ.le h1
  have h4 := brief_tail h3 h1 hβ t
  have h5 := brief_tail h3.neg h1 hβ t
  rw [sum_prior hq, mul_one] at h4 h5
  rw [mean_indicator, mean_indicator]
  have h6 := Real.exp_pos (-(t / (4 * β)))
  refine le_trans ?_ (add_le_add_right ((add_le_add h4 h5).trans (by linarith)) _)
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ξ _ => ?_
  have hw := prior_nonneg (P := P) hq ξ
  have h7 (A : Prop) [Decidable A] : 0 ≤ if A then prior P q μ ξ else 0 := by
    split_ifs
    · exact hw
    · exact le_rfl
  by_cases h8 : ∃ l, k₁ ≤ l ∧ l ≤ k₂ ∧
      t < |P.cond q μ l (fun _ => F) ξ - P.cond q μ k₁ (fun _ => F) ξ|
  swap
  · rw [ite_eq_right h8]
    exact add_nonneg (h7 _) (add_nonneg (h7 _) (h7 _))
  rw [ite_eq_left h8]
  by_cases h9 : ∃ l, k₁ ≤ l ∧ l ≤ k₂ ∧ Λ < P.cond q μ l (fun _ ω => F ω^2) ξ
  · rw [ite_eq_left h9]
    exact le_add_of_nonneg_right (add_nonneg (h7 _) (h7 _))
  refine le_add_of_nonneg_of_le (h7 _) ?_
  obtain ⟨l, hl, hl', h12⟩ := h8
  push Not at h9
  have h13 := partialSum_calmed h₂ h9 hl hl'
  rcases lt_abs.mp h12 with h14 | h14
  · refine le_add_of_le_of_nonneg (ite_eq_left ⟨l, hl'.trans h₂, ?_⟩).ge (h7 _)
    rw [h13]
    exact h14.le
  · refine le_add_of_nonneg_of_le (h7 _) (ite_eq_left ⟨l, hl'.trans h₂, ?_⟩).ge
    have h15 : partialSum (fun i ξ => -calmed P q μ F k₁ k₂ Λ (change P q μ F) i ξ) l ξ =
        -partialSum (calmed P q μ F k₁ k₂ Λ (change P q μ F)) l ξ := by simp [partialSum]
    rw [h15, h13]
    exact h14.le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
