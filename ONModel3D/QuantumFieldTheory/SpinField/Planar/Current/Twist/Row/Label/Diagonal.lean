module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Relative

/-! Collapse of two local labels onto the true double charge.
The estimate for unrestricted endpoints extends to separately
weighted labels, even when the supports intersect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : Graph I E} {q : I → ℝ} {D B : Finset α} {P : α → I}
    {K g b : ℝ}

theorem Local.weighted (h : Local G q D P B K g b) {w z : I → ℝ}
    (hw : 0 ≤ w) (hz : 0 ≤ z) :
    (∑ x, ∑ y, w x * z y * pairs G q D P x y) * b ≤
      cost K * (D.card:ℝ) * g * ∑ x, ∑ y, w x * z y * diagonal G q D P x y := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  rw [mul_assoc (w x * z y), mul_left_comm (cost K * (D.card:ℝ) * g)]
  exact mul_le_mul_of_nonneg_left (h.bound x y) (mul_nonneg (hw x) (hz y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
