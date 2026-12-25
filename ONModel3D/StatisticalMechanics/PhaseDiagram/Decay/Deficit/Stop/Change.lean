module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Column

/-! The change of a column from its start, non-gaussianity/positive/active.md (6): the rows which
rise cost the strength times the column, and all other parts are small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open Finset

/-- The largest change of a column, for any factor of the rows which rise. -/
theorem change_le {p : ℝ} (hp : 2 ≤ p) : ∃ C > 0, ∀ (K : ℕ) (E B : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype B] (w : Record K → ℝ)
    (d D : Fin K → Record K → E) (lo hi : B → ℕ) (U : B → E →L[ℝ] E) (S r a N : Record K → ℝ),
    (∀ ξ, 0 ≤ w ξ) → Difference w d → (∀ ξ, 0 ≤ S ξ) → (∀ ξ, 0 ≤ r ξ) →
    (∀ ξ, 0 ≤ a ξ) → (∀ ξ, 0 ≤ N ξ) →
    (∀ ξ, ∀ k ≤ K, ‖partialSum D k ξ‖ ≤ a ξ) →
    (∀ ξ, ∑ b, ‖U b (∑ i : Fin K with lo b ≤ i.val ∧ i.val < hi b, (d i ξ + D i ξ))‖ ^ 2 ≤ r ξ ^ 2) →
    (∀ ξ, ∑ b, ‖U b (∑ i : Fin K with lo b ≤ i.val ∧ i.val < hi b, D i ξ)‖ ^ 2 ≤ a ξ ^ 2) →
    (∀ ξ, ∑ i, ‖d i ξ‖ ^ 2 ≤ S ξ ^ 2 + 4 * (∑ i : Fin K, ∑ b,
      if lo b ≤ i.val ∧ i.val < hi b then ‖U b (d i ξ)‖ ^ 2 else 0) + N ξ ^ 2) →
    ∀ X : Record K → ℝ, (∀ ξ, 0 ≤ X ξ) →
      (∀ ξ, ∃ k ≤ K, X ξ ≤ ‖partialSum d k ξ + partialSum D k ξ‖) →
      ∑ ξ, w ξ * X ξ ^ p ≤ C * ∑ ξ, w ξ * (S ξ ^ p + r ξ ^ p + a ξ ^ p + N ξ ^ p) := by
  obtain ⟨C₁,hC₁,h₁⟩ := maximal_le hp
  obtain ⟨C₂,hC₂,h₂⟩ := segment_le hp
  have hp0 : 0 < p := by linarith
  let c : ℝ := 3 ^ p
  have hc : 0 < c := by positivity
  refine ⟨c * (C₁ * (c * (1 + 2^p * C₂)) + 1),by positivity,fun K E B _ _ _ w d D lo hi U S r a N hw hd hS hr ha
    hN hD hrd had hV X hX hXk => ?_⟩
  let g (ξ : Record K) : ℝ := ∑ i : Fin K, ∑ b,
    if lo b ≤ i.val ∧ i.val < hi b then ‖U b (d i ξ)‖ ^ 2 else 0
  let v (ξ : Record K) : ℝ := ∑ i, ‖d i ξ‖ ^ 2
  have hg (ξ : Record K) : 0 ≤ g ξ := sum_nonneg fun i _ => sum_nonneg fun b _ => by
    split_ifs <;> positivity
  have hv (ξ : Record K) : 0 ≤ v ξ := sum_nonneg fun i _ => sq_nonneg _
  have half {x : ℝ} (hx : 0 ≤ x) : x ^ (p/2) = √x ^ p := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hx]
    ring_nf
  let Tr := ∑ ξ, w ξ * r ξ ^ p
  let Ta := ∑ ξ, w ξ * a ξ ^ p
  let Tn := ∑ ξ, w ξ * N ξ ^ p
  let Ts := ∑ ξ, w ξ * S ξ ^ p
  let Tm := ∑ ξ, w ξ * maximal d ξ ^ p
  let Tv := ∑ ξ, w ξ * v ξ ^ (p/2)
  let Tg := ∑ ξ, w ξ * g ξ ^ (p/2)
  have pos {x : Record K → ℝ} (hx : ∀ ξ, 0 ≤ x ξ) : 0 ≤ ∑ ξ, w ξ * x ξ ^ p :=
    sum_nonneg fun ξ _ => mul_nonneg (hw ξ) (Real.rpow_nonneg (hx ξ) p)
  have hTr : 0 ≤ Tr := pos hr
  have hTa : 0 ≤ Ta := pos ha
  have hTn : 0 ≤ Tn := pos hN
  have hTs : 0 ≤ Ts := pos hS
  have e₁ : Tg ≤ C₂ * (Tr + Ta) := by
    refine (h₂ K E B w d D lo hi U r a hw hd hr ha hrd had).trans_eq ?_
    simp only [Tr,Ta,mul_add,sum_add_distrib]
  have e₂ : Tv ≤ c * (Ts + 2^p * Tg + Tn) := by
    have h₃ : Tv ≤ ∑ ξ, w ξ * (c * (S ξ ^ p + 2 ^ p * g ξ ^ (p/2) + N ξ ^ p)) := by
      refine sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left ?_ (hw ξ)
      have hG0 := Real.sqrt_nonneg (g ξ)
      have h₄ : √(v ξ) ≤ S ξ + 2 * √(g ξ) + N ξ := by
        refine Real.sqrt_le_iff.mpr ⟨by linarith [hN ξ,hS ξ],(hV ξ).trans ?_⟩
        change _ + 4 * g ξ + _ ≤ _
        have h₅ := Real.sq_sqrt (hg ξ)
        have h₆ := mul_nonneg (hS ξ) hG0
        have h₇ := mul_nonneg (hS ξ) (hN ξ)
        have h₈ := mul_nonneg hG0 (hN ξ)
        nlinarith
      rw [half (hv ξ),half (hg ξ)]
      refine (Real.rpow_le_rpow (Real.sqrt_nonneg _) h₄ hp0.le).trans
        ((add_three_rpow_le hp0.le (hS ξ) (by positivity) (hN ξ)).trans_eq ?_)
      rw [Real.mul_rpow (by norm_num) hG0]
    refine h₃.trans_eq ?_
    simp only [Ts,Tg,Tn,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun ξ _ => by ring
  have e₃ : Tm ≤ C₁ * Tv := h₁ K E w d hw hd
  have e₄ : ∑ ξ, w ξ * X ξ ^ p ≤ c * (Tm + Ta) := by
    have h₃ : ∑ ξ, w ξ * X ξ ^ p ≤ ∑ ξ, w ξ * (c * (maximal d ξ ^ p + a ξ ^ p)) := by
      refine sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left ?_ (hw ξ)
      obtain ⟨k,hk,h₄⟩ := hXk ξ
      have h₅ : X ξ ≤ maximal d ξ + a ξ + 0 := by
        have h₆ := norm_add_le (partialSum d k ξ) (partialSum D k ξ)
        linarith [le_maximal (ξ := ξ) d hk,hD ξ k hk]
      refine (Real.rpow_le_rpow (hX ξ) h₅ hp0.le).trans
        ((add_three_rpow_le hp0.le (maximal_nonneg d) (ha ξ) le_rfl).trans_eq ?_)
      rw [Real.zero_rpow hp0.ne',add_zero]
    refine h₃.trans_eq ?_
    simp only [Tm,Ta,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun ξ _ => by ring
  let Q := Ts + Tr + Ta + Tn
  have e₅ : Tv ≤ c * (1 + 2^p * C₂) * Q := by
    have h2 : (0:ℝ) < 2^p := by positivity
    have h₃ := mul_le_mul_of_nonneg_left e₁ h2.le
    have h₄ : Ts + 2^p * Tg + Tn ≤ (1 + 2^p * C₂) * Q := by
      have h₅ : 0 ≤ 2^p * C₂ * (Ts + Tn) := by positivity
      simp only [Q]
      linarith
    rw [mul_assoc]
    exact e₂.trans (mul_le_mul_of_nonneg_left h₄ hc.le)
  have e₆ : ∑ ξ, w ξ * (S ξ ^ p + r ξ ^ p + a ξ ^ p + N ξ ^ p) = Q := by
    simp only [Q,Ts,Tr,Ta,Tn,← sum_add_distrib,mul_add]
  rw [e₆,mul_assoc]
  refine e₄.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
  have h₃ := mul_le_mul_of_nonneg_left e₅ hC₁.le
  have h₄ : Ta ≤ Q := by simp only [Q]; linarith
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
