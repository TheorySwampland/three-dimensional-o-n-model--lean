module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Loss

/-! The lower bound from a selected window in `twoleg/jump.md`.
All means on the right use the full original sampling sets. The
two powers of the small cardinality are not lost on restriction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open NonGaussian.Bridge

variable {I E α β : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Graph I E) (q : I → ℝ) (T : Finset α) (P : α → I)
    {F F' : Finset β} (Q : β → I) {D U H a u : ℝ} {y : I}

def meanLoss (F : Finset β) (y : I) : ℝ :=
  (∑ v ∈ F, loss G q T P y (Q v)) / (F.card * (T.card : ℝ)^2)

def mean (F : Finset β) (y : I) : ℝ :=
  (∑ v ∈ F, response G q y (Q v)) / F.card

theorem meanLoss_nonneg (hq : 0 ≤ q) (F : Finset β) (y : I) :
    0 ≤ meanLoss G q T P Q F y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => loss_nonneg G q T P hq ..) (by positivity)

theorem window (hq : 0 ≤ q) (hT : T.Nonempty) (hF : F.Nonempty)
    (hD : 0 ≤ D) (hU : 0 ≤ U) (hH : 0 ≤ H) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hr : ∀ i ∈ T, ∑ j ∈ T, response G q (P i) (P j) ≤ U * T.card)
    (hf : F' ⊆ F) (h : ∀ v ∈ F', Retained G q T P D H y (Q v))
    (hy : ∀ i ∈ T, a ≤ response G q y (P i))
    (hv : u * F.card * T.card ≤ ∑ v ∈ F', ∑ i ∈ T, response G q (P i) (Q v)) :
    (a * u)^2 ≤ mean G q Q F y * (2 * D * U * H * meanLoss G q T P Q F y) := by
  have hw := gain G q T P Q hq hT hD hU hH hr hf h
  have ht : a * (u * F.card * T.card) ≤
      ∑ v ∈ F', ∑ i ∈ T, response G q y (P i) * response G q (P i) (Q v) := by
    refine (mul_le_mul_of_nonneg_left hv ha).trans ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (hy i hi) (response_nonneg ..)
  have he := (pow_le_pow_left₀ (by positivity) ht 2).trans hw
  have h₁ : 0 < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have h₂ : 0 < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (mul_pos h₁ h₂))
  refine le_trans (le_of_eq ?_) (he.trans_eq ?_)
  · ring
  unfold mean meanLoss
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
end
