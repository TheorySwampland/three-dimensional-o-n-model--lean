module

public import ONModel3D.StatisticalMechanics.Susceptibility.Gram.Table

/-! The finite-graph four-point inequality of embedding/gram for a signed
test, in the normalization of xy-cft/kelvin/bond (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Gram

open QuantumFieldTheory.SpinField.NonGaussian
open Bridge.Chain (spread)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

/-- The two nonnegative tables may be distinct. No restriction is imposed on
the sign of the other two legs, which use the same test. -/
theorem mixed (g : Bridge.Graph I E) (q f ψ φ : I → ℝ) (hp : 0 ≤ ψ) (hr : 0 ≤ φ) :
    (∑ a, ∑ b, ψ a * φ b * Bond.same g q f a b) ≤
      2 * (∑ a, ψ a * spread g f q a) * (∑ b, φ b * spread g f q b) := by
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  exact (mul_le_mul_of_nonneg_left (entry g q f a b)
    (mul_nonneg (hp a) (hr b))).trans_eq (by ring)

/-- The upper bound on the two same-sign insertions in the bridge formula. -/
theorem bound (g : Bridge.Graph I E) {q : I → ℝ} (_hq : 0 ≤ q) (f ψ : I → ℝ) (hp : 0 ≤ ψ) :
    (∑ a, ∑ b, ψ a * ψ b * Bond.same g q f a b) ≤ 2 * (∑ a, ψ a * spread g f q a)^2 := by
  rw [sq, ← mul_assoc]
  exact mixed g q f ψ ψ hp hp

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Gram
end
