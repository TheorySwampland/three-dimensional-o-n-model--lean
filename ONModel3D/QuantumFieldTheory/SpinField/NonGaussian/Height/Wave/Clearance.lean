module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave.Variation

/-! Separate the long-wave contribution from that of the last short
segment. Each intervening wave contracts the inherited part by
three quarters, while a missing wave contracts it by one half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave

def variationCost (δ e : ℝ) (j : ℕ) := 48 * (δ + e * (3/4)^j)

variable {F : Space → ℝ} {v k j n : ℕ} {δ e θ : ℝ}

theorem cost_nonneg (hδ : 0 ≤ δ) (he : 0 ≤ e) (j : ℕ) : 0 ≤ variationCost δ e j := by
  unfold variationCost
  positivity

theorem cost_anti (δ : ℝ) (he : 0 ≤ e) : Antitone (variationCost δ e) := by
  intro m n h
  unfold variationCost
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) he)) (by norm_num)

theorem Variation.skip (h : Variation F v (variationCost δ e j)) (hn : n ≤ v)
    (hδ : 0 ≤ δ) (he : 0 ≤ e) :
    Variation F n (variationCost δ e (j + (v-n))) := by
  induction v, hn using Nat.le_induction generalizing j with
  | base => simpa using h
  | succ v hv ih =>
    have hh : Variation F v (variationCost δ e (j+1)) := by
      refine h.half.mono ?_
      unfold variationCost
      rw [pow_succ]
      linarith only [hδ,mul_nonneg he (show 0 ≤ (3/4:ℝ)^j by positivity)]
    rw [show j+(v+1-n) = j+1+(v-n) by omega]
    exact ih hh

theorem Variation.waves (h : Variation F v (variationCost δ e j)) (hk : k ≤ v)
    (hδ : 0 ≤ δ) (he : 0 ≤ e) (hθ : 0 ≤ θ) (ht : θ ≤ δ) (hs : 12*θ ≤ 1/10)
    (ω : ℕ → Coeff) :
    Variation (F ∘ block ω θ v k) (v-k) (variationCost δ e (j+k)) := by
  induction k generalizing F v j with
  | zero => exact h
  | succ k ih =>
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show v ≠ 0 by omega)
    have hh : Variation (F ∘ phi (ω (v+1)) θ (2^(v+1))) v (variationCost δ e (j+1)) := by
      refine (h.step (cost_nonneg hδ he j) _ hθ hs).mono ?_
      unfold variationCost
      rw [pow_succ]
      linarith only [ht]
    rw [show j+(k+1) = j+1+k by omega,Nat.succ_sub_succ]
    exact ih hh (by omega)

theorem Variation.short (h : Variation F (v+1) (variationCost δ e 0))
    (hδ : 0 ≤ δ) (he : 0 ≤ e) (hs : 12*e ≤ 1/10) (ω : ℕ → Coeff) :
    Variation (F ∘ block ω e (v+1) 1) v (variationCost δ e 0) := by
  refine (h.step (cost_nonneg hδ he 0) (ω (v+1)) he hs).mono ?_
  unfold variationCost
  linarith only [hδ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave
end
