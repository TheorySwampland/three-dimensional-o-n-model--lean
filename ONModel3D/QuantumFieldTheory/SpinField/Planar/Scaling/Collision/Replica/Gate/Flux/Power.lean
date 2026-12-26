module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate.Definition

/-! Count the remaining endpoint weights after removing a specified
occurrence. No division by a weight is needed, even at a vanishing
endpoint unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate

open NonGaussian.Bridge
open Collision.Group (total)
open Weight (prod prod_nonneg)

variable {I E : Type} [Fintype I]

private theorem prod_le_pow {a : I → ℝ} {c : ℝ} {x : I → ℕ} (ha : 0 ≤ a)
    (h : ∀ i, x i ≠ 0 → a i ≤ c) : prod a x ≤ c ^ total x := by
  rw [total, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => pow_nonneg (ha i) (x i)) fun i _ => ?_
  by_cases hi : x i = 0
  · simp [hi]
  exact pow_le_pow_left₀ (ha i) (h i hi) _

variable [Fintype E] [DecidableEq I] {g : Graph I E} {v : I → ℝ} {R : Units I}
    {d : ℕ} {r A B : ℝ} {p n s t x y : I → ℕ} {j : I}

theorem weight_le (hR : Room g v R d r A B p n s t x y) (hj : y j ≠ 0) :
    weight R p n s t x y j ≤ R.value p n s t * A ^ total x * B ^ (total y - 1) := by
  have ht := Group.total_sub_single (Nat.pos_of_ne_zero hj)
  rw [← ht, Nat.add_sub_cancel]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (prod_le_pow R.ha hR.plus) (R.value_nonneg ..))
    (prod_le_pow R.hb (fun i hi => hR.minus i (support (fun _ => Nat.sub_le _ _) hi)))
    (prod_nonneg R.hb _) (mul_nonneg (R.value_nonneg ..) (pow_nonneg hR.hA _))

theorem fee_nonneg (d : ℕ) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ fee d L :=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate
