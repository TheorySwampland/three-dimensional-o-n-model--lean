module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair.Definition

/-! Charge balance selects the vacuum or a single marked term, with
all costs nonnegative. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group

open NonGaussian.Bridge Sector

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)

theorem twin_nonneg (p n a b : I → ℕ) : 0 ≤ twin g p n a b :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (by positivity) (response_nonneg ..)) (cross_nonneg ..)

namespace Pair

variable (p n s t a b : I → ℕ)

omit [DecidableEq I] in
theorem joint_nonneg : 0 ≤ joint g p n s t a b :=
  mul_nonneg (residual_nonneg ..) (residual_nonneg ..)

omit [DecidableEq I] in
theorem empty_nonneg : 0 ≤ empty g p n s t a b :=
  mul_nonneg (mul_nonneg (residual_nonneg ..) (residual_nonneg ..)) (sq_nonneg _)

theorem pick_nonneg : 0 ≤ pick g p n s t a b :=
  Finset.sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (residual_nonneg ..)) (residual_nonneg ..))
    (sq_nonneg _)

theorem leading_nonneg : 0 ≤ leading g p n s t a b :=
  add_nonneg (add_nonneg (empty_nonneg ..) (pick_nonneg ..)) (pick_nonneg ..)

theorem different_nonneg : 0 ≤ different g p n s t a b :=
  Finset.sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (residual_nonneg ..)) (residual_nonneg ..))
    (Finset.sum_nonneg fun _ _ => mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (residual_nonneg ..)) (residual_nonneg ..))

theorem extra_nonneg : 0 ≤ extra g p n s t a b :=
  mul_nonneg (add_nonneg (twin_nonneg ..) (twice_nonneg ..)) (residual_nonneg ..)

theorem flip_nonneg : 0 ≤ flip g p n s t a b :=
  mul_nonneg (mul_nonneg (twin_nonneg ..) (residual_nonneg ..)) (residual_nonneg ..)

theorem marked_nonneg : 0 ≤ marked g p n s t a b :=
  Finset.sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (cross_nonneg ..)) (residual_nonneg ..))
    (residual_nonneg ..)

theorem cost_nonneg : 0 ≤ cost g p n s t a b :=
  add_nonneg (add_nonneg (add_nonneg (extra_nonneg ..) (flip_nonneg ..))
    (marked_nonneg ..)) (different_nonneg ..)

omit [DecidableEq I] in
theorem joint_comm : joint g p n s t a b = joint g n p t s b a := by
  rw [joint, joint, residual_comm, residual_comm g 1 (s + a)]

theorem leading_comm : leading g p n s t a b = leading g n p t s b a := by
  rw [leading, leading, add_right_comm, empty, empty, residual_comm g 1 p,
    residual_comm g 1 s, residual_comm g 1 a]

theorem error_comm : error g p n s t a b = error g n p t s b a := add_comm _ _

variable {a b}

theorem pick_zero (h : total a ≠ total b + 1) : pick g p n s t a b = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : a i = 0
  · simp [hi]
  rw [residual_unbalanced g (p := a - Pi.single i 1) (n := b) (by
    have := total_sub_single (Nat.pos_of_ne_zero hi)
    omega) 1, zero_pow (by decide : 2 ≠ 0), mul_zero]

theorem empty_zero (h : total a ≠ total b) : empty g p n s t a b = 0 := by
  rw [empty, residual_unbalanced g h 1, zero_pow (by decide : 2 ≠ 0), mul_zero]

theorem leading_even (h : total a = total b) :
    leading g p n s t a b = empty g p n s t a b := by
  rw [leading, pick_zero g p n s t (by omega), pick_zero g n p t s (by omega), add_zero, add_zero]

theorem leading_odd (h : total a = total b + 1) :
    leading g p n s t a b = pick g p n s t a b := by
  rw [leading, empty_zero g p n s t (by omega), pick_zero g n p t s (by omega), zero_add, add_zero]

theorem leading_large (h : total b + 2 ≤ total a) :
    leading g p n s t a b = 0 := by
  rw [leading, empty_zero g p n s t (by omega), pick_zero g p n s t (by omega),
    pick_zero g n p t s (by omega), add_zero, add_zero]

end Pair
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group
