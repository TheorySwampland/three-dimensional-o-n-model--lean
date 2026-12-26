module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Follow

/-! Reserving a marked positive label commutes with following a
negative end. At coincident sites the two ordered choices both have
multiplicity a(i) · (a(i) − 1). -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group

open MeasureTheory NonGaussian.Bridge Sector

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)

/-- The two choices are ordered, including when the sites coincide. -/
theorem follow_release (q : I → ℝ) (x : I) (a : I → ℕ) (i : I)
    (F : (I → ℕ) → (I → ℝ) → ℝ) :
    follow g q x a (fun a' r => (a' i : ℝ) * F (a' - Pi.single i 1) r) =
      (a i : ℝ) * follow g q x (a - Pi.single i 1) F := by
  rw [follow, follow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : (a k : ℝ) * (a - Pi.single k 1 : I → ℕ) i =
      (a i : ℝ) * (a - Pi.single i 1 : I → ℕ) k := by
    by_cases hk : k = i
    · subst k
      rfl
    · rw [Pi.sub_apply, Pi.sub_apply, Pi.single_eq_of_ne (Ne.symm hk), Pi.single_eq_of_ne hk,
        Nat.sub_zero, Nat.sub_zero, mul_comm]
  have hs : a - Pi.single k 1 - Pi.single i 1 = a - Pi.single i 1 - Pi.single k 1 :=
    funext fun _ => Nat.sub_right_comm _ _ _
  rw [integral_const_mul, ← mul_assoc, ← mul_assoc, he, hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group
