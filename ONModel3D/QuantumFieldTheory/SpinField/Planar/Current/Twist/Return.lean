module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Joint

/-! Comparing two charges using the same deleted loop. The bound
is uniform in the external labels, provided their weights are positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return

open StatisticalMechanics PhaseDiagram Susceptibility.Average
open NonGaussian.Bridge Sector
open Rotor (extend extend_nonneg extend_one extend_mono continuous_extend)
open Transfer (Reading)

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E)

open Current.Field.Trail (full cut_apply)
variable [DecidableEq V]

def upper (A : V → ℤ) (i : V) := R.read (mark (A + unit i)) / R.read (mark A)

def lower (A : V → ℤ) (i : V) := R.read (mark (A - unit i)) / R.read (mark A)

/-- Normalized weight of paths from the marked site back to itself
using only ordinary edges. -/
def loop (i : V) (A B : V → ℤ) :=
  lift R i (joint R A B) i 0 full / (unnormalized R A 1 * unnormalized R B 1)

theorem diagonal_ratio (i : V) (A : V → ℤ) (hA : 0 < R.read (mark A)) :
    candidate R i A i 0 full / unnormalized R A 1 ^ 2 = 1 - upper R A i * lower R A i := by
  have hp := R.Z_pos 1
  rw [diagonal_at_root,unnormalized_one,unnormalized_one,unnormalized_one,upper,lower]
  field_simp

theorem loop_self (i : V) (A : V → ℤ) (hA : 0 < R.read (mark A)) :
    loop R i A A = 1 - upper R A i * lower R A i := by
  have hd : joint R A A = diagonal R A := by
    funext Q
    ext q
    simp [joint,diagonal,remaining,cut_apply,sq]
  rw [loop,hd,← sq,← diagonal_ratio R i A hA]
  exact congrArg (· / _) (diagonal_sum R i A i 0 full).tsum_eq

theorem loop_nonneg (i : V) (A B : V → ℤ) : 0 ≤ loop R i A B :=
  div_nonneg (tsum_nonneg fun n => term_nonneg R i n i 0 full (joint_nonneg _ _ _))
    (mul_nonneg (unnormalized_nonneg _ _ _) (unnormalized_nonneg _ _ _))

theorem loop_square (i : V) (A B : V → ℤ) (hA : 0 < R.read (mark A))
    (hB : 0 < R.read (mark B)) :
    loop R i A B ^ 2 ≤ (1 - upper R A i * lower R A i) * (1 - upper R B i * lower R B i) := by
  rw [loop,div_pow,mul_pow,← diagonal_ratio R i A hA,← diagonal_ratio R i B hB,
    div_mul_div_comm]
  exact div_le_div_of_nonneg_right (joint_square R i A B i 0 full)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem cauchy (i : V) (A B : V → ℤ) (hA : 0 < R.read (mark A))
    (hB : 0 < R.read (mark B)) :
    loop R i A B ≤ Real.sqrt ((1 - upper R A i * lower R A i) *
      (1 - upper R B i * lower R B i)) :=
  Real.le_sqrt_of_sq_le (loop_square R i A B hA hB)

theorem branch (i : V) (A B : V → ℤ) (hA : 0 < R.read (mark A)) (hB : 0 < R.read (mark B)) :
    (upper R A i * (lower R A i - lower R B i) + lower R B i * (upper R B i - upper R A i)) / 2 ≤
      1 - loop R i A B - upper R A i * lower R B i := by
  have ha := (loop_nonneg R i A A).trans_eq (loop_self R i A hA)
  have hb := (loop_nonneg R i B B).trans_eq (loop_self R i B hB)
  have he := loop_square R i A B hA hB
  have hu : loop R i A B ≤
      ((1 - upper R A i * lower R A i) + (1 - upper R B i * lower R B i)) / 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [he,sq_nonneg ((1 - upper R A i * lower R A i) -
      (1 - upper R B i * lower R B i))]
  linarith only [hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return
end
