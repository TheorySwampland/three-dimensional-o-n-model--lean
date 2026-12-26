module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair.Lower.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Flip

/-! Reverse the neutral group on either sheet, after reserving one mark
when necessary. The product estimate keeps the unaltered moment on the
opposite sheet in each error term. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair

open NonGaussian.Bridge Sector

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)
    (p n s t : I → ℕ) {a b : I → ℕ}

theorem empty_le_joint (h : total a = total b) :
    empty g p n s t a b ≤ joint g p n s t a b +
      (flip g p n s t a b + flip g s t p n a b) := by
  have h₁ := (reverse g p n h).trans (add_le_add le_rfl (cross_le_twin g p n h.le))
  have h₂ := (reverse g s t h).trans (add_le_add le_rfl (cross_le_twin g s t h.le))
  have hl := mul_le_main (mul_nonneg (residual_nonneg ..) (residual_nonneg ..))
    (mul_nonneg (residual_nonneg ..) (residual_nonneg ..)) (residual_nonneg ..)
    (residual_nonneg ..) (twin_nonneg ..) (twin_nonneg ..) h₁ h₂
  simpa only [empty, joint, flip, pow_two, mul_assoc, mul_comm, mul_left_comm] using hl

private noncomputable def side (a b : I → ℕ) (i : I) : ℝ :=
  residual g 1 (p + Pi.single i 1) n * residual g 1 (a - Pi.single i 1) b

private theorem side_nonneg (a b : I → ℕ) (i : I) : 0 ≤ side g p n a b i :=
  mul_nonneg (residual_nonneg ..) (residual_nonneg ..)

private theorem side_le (h : total a = total b + 1) {i : I} (hi : 0 < a i) :
    side g p n a b i ≤ residual g 1 (p + a) (n + b) +
      cross g 1 (p + Pi.single i 1) n b (a - Pi.single i 1) := by
  have ht : total (a - Pi.single i 1) = total b := Nat.add_right_cancel ((total_sub_single hi).trans h)
  have hr := reverse g (p + Pi.single i 1) n ht
  rw [add_assoc p, add_comm (Pi.single i 1), restore_single hi.ne'] at hr
  exact hr

private theorem one_mark_le (b : I → ℕ) {i : I} (hi : 0 < a i) :
    cross g 1 (p + Pi.single i 1) n b (a - Pi.single i 1) * side g s t a b i ≤
      marked g p n s t a b := by
  let row (j : I) := (a j : ℝ) * cross g 1 (p + Pi.single j 1) n b (a - Pi.single j 1) *
    residual g 1 (s + Pi.single j 1) t * residual g 1 (a - Pi.single j 1) b
  have hr (j : I) : 0 ≤ row j :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (cross_nonneg ..))
      (residual_nonneg ..)) (residual_nonneg ..)
  have ht : row i ≤ marked g p n s t a b :=
    Finset.single_le_sum (f := row) (fun j _ => hr j) (Finset.mem_univ i)
  refine le_trans ?_ ht
  simp only [row, side, mul_assoc]
  exact le_mul_of_one_le_left (mul_nonneg (cross_nonneg ..) (side_nonneg ..)) (by exact_mod_cast hi)

private theorem side_mul_le (h : total a = total b + 1) {i : I} (hi : 0 < a i) :
    side g p n a b i * side g s t a b i ≤
      joint g p n s t a b + (marked g p n s t a b + marked g s t p n a b) := by
  have hl := mul_le_main (side_nonneg ..) (side_nonneg ..) (residual_nonneg ..)
    (residual_nonneg ..) (cross_nonneg ..) (cross_nonneg ..)
    (side_le g p n h hi) (side_le g s t h hi)
  rw [mul_comm (side g p n a b i) (cross ..)] at hl
  exact hl.trans (add_le_add le_rfl (add_le_add (one_mark_le g p n s t b hi)
    (one_mark_le g s t p n b hi)))

theorem pick_le_joint (h : total a = total b + 1) :
    pick g p n s t a b ≤ joint g p n s t a b +
      (marked g p n s t a b + marked g s t p n a b) + different g p n s t a b := by
  have ha : a ≠ 0 := by
    intro he
    rw [he, total_zero] at h
    omega
  have hd := diagonal_le ha (side g p n a b) (side g s t a b)
    (side_nonneg g p n a b) (side_nonneg g s t a b) (fun _ hi => side_mul_le g p n s t h hi)
  have he : pick g p n s t a b = ∑ i, (a i : ℝ) * side g p n a b i * side g s t a b i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold side
    ring
  rw [he]
  simpa only [side, different, mul_assoc] using hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair
