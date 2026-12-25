module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Segment

/-! One column with a common stop, positive/single.md (7): the rows which rise cost a small
multiple of the column, the rows with a fixed future are paid by the readings at the ends of the
segments and the drift, and the rest of the noise is given. The small multiple is absorbed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open Finset

/-- The largest value of a column and its square function. -/
theorem column_le {p : ℝ} (hp : 2 ≤ p) : ∃ A > 0, ∃ C > 0, ∀ (K : ℕ) (E B : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype B] (w : Record K → ℝ)
    (d D : Fin K → Record K → E) (lo hi : B → ℕ) (U : B → E →L[ℝ] E) (z S r a N : Record K → ℝ),
    (∀ ξ, 0 ≤ w ξ) → Difference w d → (∀ ξ, 0 ≤ z ξ) → (∀ ξ, 0 ≤ S ξ) → (∀ ξ, 0 ≤ r ξ) →
    (∀ ξ, 0 ≤ a ξ) → (∀ ξ, 0 ≤ N ξ) →
    (∀ ξ, ∃ k ≤ K, S ξ ≤ z ξ + ‖partialSum d k ξ‖ + ‖partialSum D k ξ‖) →
    (∀ ξ, ∀ k ≤ K, ‖partialSum D k ξ‖ ≤ a ξ) →
    (∀ ξ, ∑ b, ‖U b (∑ i : Fin K with lo b ≤ i.val ∧ i.val < hi b, (d i ξ + D i ξ))‖ ^ 2 ≤ r ξ ^ 2) →
    (∀ ξ, ∑ b, ‖U b (∑ i : Fin K with lo b ≤ i.val ∧ i.val < hi b, D i ξ)‖ ^ 2 ≤ a ξ ^ 2) →
    (∀ ξ, ∑ i, ‖d i ξ‖ ^ 2 ≤ (A * S ξ) ^ 2 + 4 * (∑ i : Fin K, ∑ b,
      if lo b ≤ i.val ∧ i.val < hi b then ‖U b (d i ξ)‖ ^ 2 else 0) + N ξ ^ 2) →
    ∑ ξ, w ξ * S ξ ^ p + ∑ ξ, w ξ * (∑ i, ‖d i ξ‖ ^ 2) ^ (p/2) ≤
      C * ∑ ξ, w ξ * (z ξ ^ p + r ξ ^ p + a ξ ^ p + N ξ ^ p) := by
  obtain ⟨C₁,hC₁,h₁⟩ := maximal_le hp
  obtain ⟨C₂,hC₂,h₂⟩ := segment_le hp
  have hp0 : 0 < p := by linarith
  let c : ℝ := 3 ^ p
  have hc : 0 < c := by positivity
  let α : ℝ := 1 / (2 * c^2 * C₁)
  have hα : 0 < α := by positivity
  have hA : (α ^ (1/p)) ^ p = α := by
    rw [← Real.rpow_mul hα.le,one_div,inv_mul_cancel₀ hp0.ne',Real.rpow_one]
  let M : ℝ := c * α * c + c * 2 ^ p * C₂ + c
  have hM : 0 < M := by positivity
  refine ⟨α ^ (1/p),by positivity,2 * M + c * (1 + 2 * C₁ * M),by positivity,
    fun K E B _ _ _ w d D lo hi U z S r a N hw hd hz hS hr ha hN hs hD hrd had hV => ?_⟩
  let g (ξ : Record K) : ℝ := ∑ i : Fin K, ∑ b,
    if lo b ≤ i.val ∧ i.val < hi b then ‖U b (d i ξ)‖ ^ 2 else 0
  let v (ξ : Record K) : ℝ := ∑ i, ‖d i ξ‖ ^ 2
  have hg (ξ : Record K) : 0 ≤ g ξ := sum_nonneg fun i _ => sum_nonneg fun b _ => by
    split_ifs <;> positivity
  have hv (ξ : Record K) : 0 ≤ v ξ := sum_nonneg fun i _ => sq_nonneg _
  have half {x : ℝ} (hx : 0 ≤ x) : x ^ (p/2) = √x ^ p := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hx]
    ring_nf
  let Tz := ∑ ξ, w ξ * z ξ ^ p
  let Tr := ∑ ξ, w ξ * r ξ ^ p
  let Ta := ∑ ξ, w ξ * a ξ ^ p
  let Tn := ∑ ξ, w ξ * N ξ ^ p
  let Ts := ∑ ξ, w ξ * S ξ ^ p
  let Tv := ∑ ξ, w ξ * v ξ ^ (p/2)
  let Tg := ∑ ξ, w ξ * g ξ ^ (p/2)
  have pos {x : Record K → ℝ} (hx : ∀ ξ, 0 ≤ x ξ) : 0 ≤ ∑ ξ, w ξ * x ξ ^ p :=
    sum_nonneg fun ξ _ => mul_nonneg (hw ξ) (Real.rpow_nonneg (hx ξ) p)
  have hTz : 0 ≤ Tz := pos hz
  have hTr : 0 ≤ Tr := pos hr
  have hTa : 0 ≤ Ta := pos ha
  have hTn : 0 ≤ Tn := pos hN
  have e₁ : Tg ≤ C₂ * (Tr + Ta) := by
    refine (h₂ K E B w d D lo hi U r a hw hd hr ha hrd had).trans_eq ?_
    simp only [Tr,Ta,mul_add,sum_add_distrib]
  have e₂ : Ts ≤ c * (Tz + C₁ * Tv + Ta) := by
    have h₃ : Ts ≤ ∑ ξ, w ξ * (c * (z ξ ^ p + maximal d ξ ^ p + a ξ ^ p)) := by
      refine sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left ?_ (hw ξ)
      obtain ⟨k,hk,h₄⟩ := hs ξ
      have h₅ : S ξ ≤ z ξ + maximal d ξ + a ξ := by linarith [le_maximal (ξ := ξ) d hk,hD ξ k hk]
      exact (Real.rpow_le_rpow (hS ξ) h₅ hp0.le).trans
        (add_three_rpow_le hp0.le (hz ξ) (maximal_nonneg d) (ha ξ))
    refine h₃.trans ?_
    have h₄ : ∑ ξ, w ξ * (c * (z ξ ^ p + maximal d ξ ^ p + a ξ ^ p)) =
        c * (Tz + ∑ ξ, w ξ * maximal d ξ ^ p + Ta) := by
      simp only [Tz,Ta,← sum_add_distrib,mul_sum]
      exact sum_congr rfl fun ξ _ => by ring
    rw [h₄]
    exact mul_le_mul_of_nonneg_left (by linarith [h₁ K E w d hw hd]) hc.le
  have e₃ : Tv ≤ c * (α * Ts + 2 ^ p * Tg + Tn) := by
    have h₃ : Tv ≤ ∑ ξ, w ξ * (c * (α * S ξ ^ p + 2 ^ p * g ξ ^ (p/2) + N ξ ^ p)) := by
      refine sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left ?_ (hw ξ)
      have hA0 : 0 ≤ α ^ (1/p) * S ξ := mul_nonneg (by positivity) (hS ξ)
      have hG0 := Real.sqrt_nonneg (g ξ)
      have h₄ : √(v ξ) ≤ α ^ (1/p) * S ξ + 2 * √(g ξ) + N ξ := by
        refine Real.sqrt_le_iff.mpr ⟨by linarith [hN ξ],(hV ξ).trans ?_⟩
        change _ + 4 * g ξ + _ ≤ _
        have h₅ := Real.sq_sqrt (hg ξ)
        have h₆ := mul_nonneg hA0 hG0
        have h₇ := mul_nonneg hA0 (hN ξ)
        have h₈ := mul_nonneg hG0 (hN ξ)
        nlinarith
      rw [half (hv ξ),half (hg ξ)]
      refine (Real.rpow_le_rpow (Real.sqrt_nonneg _) h₄ hp0.le).trans
        ((add_three_rpow_le hp0.le hA0 (by positivity) (hN ξ)).trans_eq ?_)
      rw [Real.mul_rpow (by positivity) (hS ξ),hA,Real.mul_rpow (by norm_num) hG0]
    refine h₃.trans_eq ?_
    simp only [Ts,Tg,Tn,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun ξ _ => by ring
  have e₄ : c * α * (c * C₁) = 1/2 := by
    simp only [α]
    field_simp
  let Q := Tz + Tr + Ta + Tn
  have e₅ : Tv ≤ 2 * M * Q := by
    have h₃ : Tv ≤ c * α * (c * C₁) * Tv + (c * α * c * (Tz + Ta) + c * 2 ^ p * C₂ * (Tr + Ta) + c * Tn) := by
      have h₄ := mul_le_mul_of_nonneg_left e₂ (by positivity : 0 ≤ c * α)
      have h₅ := mul_le_mul_of_nonneg_left e₁ (by positivity : 0 ≤ c * 2 ^ p)
      linarith
    rw [e₄] at h₃
    have h₄ : 0 ≤ c * α * c := by positivity
    have h₅ : 0 ≤ c * 2 ^ p * C₂ := by positivity
    have h₆ : c * α * c * (Tz + Ta) + c * 2 ^ p * C₂ * (Tr + Ta) + c * Tn ≤ M * Q := by
      have h₇ := mul_nonneg h₄ (add_nonneg hTr hTn)
      have h₈ := mul_nonneg h₅ (add_nonneg hTz hTn)
      have h₉ := mul_nonneg hc.le (add_nonneg (add_nonneg hTz hTr) hTa)
      simp only [M,Q]
      linarith
    linarith
  have e₆ : Ts ≤ c * (1 + 2 * C₁ * M) * Q := by
    have h₃ : Tz + C₁ * Tv + Ta ≤ (1 + 2 * C₁ * M) * Q := by
      have h₄ := mul_le_mul_of_nonneg_left e₅ hC₁.le
      have h₅ : Tz + Ta ≤ Q := by simp only [Q]; linarith
      linarith
    rw [mul_assoc]
    exact e₂.trans (mul_le_mul_of_nonneg_left h₃ hc.le)
  have e₇ : ∑ ξ, w ξ * (z ξ ^ p + r ξ ^ p + a ξ ^ p + N ξ ^ p) = Q := by
    simp only [Q,Tz,Tr,Ta,Tn,← sum_add_distrib,mul_add]
  rw [e₇,add_mul]
  change Ts + Tv ≤ _
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
