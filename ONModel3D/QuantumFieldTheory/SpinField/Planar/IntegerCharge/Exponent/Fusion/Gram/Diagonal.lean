module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.ScaleEight
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.ScaleSix
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Forward

/-! On one shell no separation between the two mediators is needed.
This estimate precedes spatial averaging and passage to the limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram

open Scaling.Collision NonGaussian QFTInfra.Foundation

variable {ν : State} {P Q T U : Point 2 × Point 2} {a b' c K L R : ℝ}

theorem read_nonneg (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (k : ℕ)
    (p n : List (Point 2)) : 0 ≤ read ν z k p n :=
  mul_nonneg (pow_nonneg (z _).property.le _) (siteMoment_nonneg hν _ _)

theorem read_bound (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (k : ℕ)
    (hp : Price a b' c K L R) (hc : UpperCost (read ν z k) P Q T U a b' K L R) :
    b (read ν z k) P Q T U ≤ (1+8*K)*L*R := by
  have hs : Signs (read ν z k) P T U := by
    constructor <;> intros <;> apply read_nonneg hν
  have hm : Moves (read ν z k) P Q T U :=
    ⟨read_up hν z k P Q T U, read_remove hν z k Q P.1 U T.1,
      fun i _ => read_remove hν z k Q P.1 T i⟩
  have ht := upper_error hp hs hm hc
  have hh := mul_le_mul hc.near hc.far
    (show 0 ≤ f (read ν z k) Q U by apply read_nonneg hν) hp.left.le
  have hw := mul_le_mul_of_nonneg_left hp.ordered (mul_nonneg (mul_nonneg
    (mul_nonneg (show (0:ℝ) ≤ 8 by norm_num) hp.ratio.le) hp.left.le) hp.right.le)
  apply le_of_mul_le_mul_left _ hp.near
  linarith only [ht,hw,mul_le_mul_of_nonneg_left hh hp.near.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram
