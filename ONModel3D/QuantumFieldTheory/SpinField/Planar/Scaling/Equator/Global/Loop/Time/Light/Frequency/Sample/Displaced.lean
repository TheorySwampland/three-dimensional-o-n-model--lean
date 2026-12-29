module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Sample.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Extend

/-! # Displaced matrix elements as signed samples -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (A X Y : E →L[ℂ] E)

/-- For a positive sample the first reading precedes the second.
For a negative sample the order is reversed, with the total heat length fixed. -/
def displacedSample (x y : E) (L : ℕ) (j : ℤ) : ℂ :=
  if 0 ≤ j then ⟪x, (A^(L-j.natAbs) * X * A^j.natAbs * Y * A^L) y⟫_ℂ
  else ⟪x, (A^L * Y * A^j.natAbs * X * A^(L-j.natAbs)) y⟫_ℂ

theorem displaced_eq_signed (hXY : Commute X Y) (x y : E) (odd : Bool) (m L : ℕ) :
    ⟪x, displaced A X Y odd m L y⟫_ℂ = signed odd m (displacedSample A X Y x y L) := by
  have hforward (j : ℕ) :
      displacedSample A X Y x y L (j : ℤ) = ⟪x, (A^(L-j) * X * A^j * Y * A^L) y⟫_ℂ := by
    simp only [displacedSample, Int.natCast_nonneg, ite_true, Int.natAbs_natCast]
  have hreverse (j : ℕ) :
      displacedSample A X Y x y L (-(j : ℤ)) = ⟪x, (A^L * Y * A^j * X * A^(L-j)) y⟫_ℂ := by
    by_cases hj : j = 0
    · subst j
      simp only [Nat.cast_zero, neg_zero, displacedSample, le_refl, ite_true, Int.natAbs_zero,
        Nat.sub_zero, pow_zero, mul_one]
      rw [mul_assoc (A^L) X Y, hXY.eq, ← mul_assoc]
    · have hneg : ¬ 0 ≤ -(j : ℤ) := by omega
      simp only [displacedSample, ite_eq_right hneg, Int.natAbs_neg, Int.natAbs_natCast]
  simp only [displaced_sum, sub_apply, inner_sub_right, sum_apply, inner_sum, smul_apply,
    inner_smul_right, signed, hforward, hreverse, mul_sub, Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (phase odd) ((test odd m).coeff j), mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
