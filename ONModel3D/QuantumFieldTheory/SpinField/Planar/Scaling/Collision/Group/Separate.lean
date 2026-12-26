module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Separate.Cross

/-! Two crossings of a group with at least two surplus positive legs.
The second application uses the actual remaining multiplicities. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group

open NonGaussian.Bridge Sector

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (g : Graph I E) {p n a b : I → ℕ}

theorem separate_twice_at (q : I → ℝ) (h : total n + 2 ≤ total p) :
    residual g q (p + a) (n + b) ≤ twice g q p n a b := by
  refine (separate_at g q (p := p) (n := n) (a := a) (b := b) (by omega)).trans ?_
  rw [cross, twice]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hi : p i = 0
  · simp only [hi, Nat.cast_zero, zero_mul, le_refl]
  have hp := total_sub_single (Nat.pos_of_ne_zero hi)
  exact mul_le_mul_of_nonneg_left (separate_at g q (by omega))
    (mul_nonneg (by positivity) (response_nonneg _ _ _ _))

theorem separate_twice (h : total n + 2 ≤ total p) :
    residual g 1 (p + a) (n + b) ≤ twice g 1 p n a b :=
  separate_twice_at g 1 h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group
