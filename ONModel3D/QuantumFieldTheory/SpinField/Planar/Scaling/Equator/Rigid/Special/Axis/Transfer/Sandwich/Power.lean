module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich

/-! Repeated sandwiches merge the two adjacent copies of the same heat step. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

theorem sandwich_pow_succ {M : Type*} [Monoid M] (H B : M) (n : ℕ) :
    (H * B * H) ^ (n+1) = H * B * (H^2 * B)^n * H := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (H*B*H) (n+1), ih, pow_succ' (H^2*B) n, pow_two]
    simp only [mul_assoc]

theorem sandwich_selfAdjoint {M : Type*} [Monoid M] [StarMul M] {H B : M}
    (hH : IsSelfAdjoint H) (hB : IsSelfAdjoint B) : IsSelfAdjoint (H * B * H) := by
  rw [IsSelfAdjoint, star_mul, star_mul, hH.star_eq, hB.star_eq, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
