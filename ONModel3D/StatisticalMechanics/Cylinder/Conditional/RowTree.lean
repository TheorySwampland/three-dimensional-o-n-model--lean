module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Row
import Mathlib.Tactic

/-! The two free labels of the extensive square leave one volume factor in a row sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset
variable {I : Type} [Fintype I] [Nonempty I] {K : ℝ} {a : I → I → ℝ}

def two (a : I → I → ℝ) (i x y : I) := a i x + a i y

omit [Nonempty I] in
theorem Rows.two_nonneg (ha : Rows a K) (i x y : I) : 0 ≤ two a i x y :=
  add_nonneg (ha.nonneg i x) (ha.nonneg i y)

omit [Nonempty I] in
theorem Rows.sum_two (ha : Rows a K) (i : I) :
    (∑ x, ∑ y, two a i x y) ≤ 2 * Fintype.card I * K := by
  simp only [two, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (ha.row i) (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

omit [Nonempty I] in
theorem Rows.col_two (ha : Rows a K) (x y : I) :
    (∑ i, two a i x y) ≤ 2 * K := by
  rw [two_mul]
  simp only [two, sum_add_distrib]
  exact add_le_add (ha.col x) (ha.col y)

def through (a : I → I → ℝ) (i j : I) :=
  (∑ x, ∑ y, tree (two a i x y) (two a j x y) (a i j)) / Fintype.card I

omit [Nonempty I] in
theorem Rows.sum_tree (ha : Rows a K) (i : I) (x y : I) :
    (∑ j, tree (two a i x y) (two a j x y) (a i j)) ≤
      3 * K * two a i x y + ∑ j, a i j * two a j x y := by
  unfold tree
  simp only [mul_add, sum_add_distrib, ← mul_sum, ← sum_mul]
  have hm := mul_le_mul_of_nonneg_left (ha.col_two x y) (ha.two_nonneg i x y)
  have hn := mul_le_mul_of_nonneg_right (ha.row i) (ha.two_nonneg i x y)
  linarith only [hm,hn]

theorem Rows.sum_through (ha : Rows a K) (i : I) : ∑ j, through a i j ≤ 8 * K ^ 2 := by
  have hk := ha.K_nonneg
  have hv : 0 < (Fintype.card I : ℝ) := by positivity
  unfold through
  rw [← sum_div, div_le_iff₀ hv, sum_comm]
  simp_rw [sum_comm (s := univ) (t := univ)
    (f := fun j y => tree (two a i _ y) (two a j _ y) (a i j))]
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => ha.sum_tree i x y).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  have he : (∑ x, ∑ y, ∑ j, a i j * two a j x y) ≤
      K * (2 * Fintype.card I * K) := by
    rw [show (∑ x, ∑ y, ∑ j, a i j * two a j x y) =
        ∑ j, a i j * ∑ x, ∑ y, two a j x y from ?_]
    · exact (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ha.sum_two j)
        (ha.nonneg i j)).trans (by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (ha.row i) (by positivity))
    · simp only [mul_sum]
      rw [sum_comm (f := fun j x => ∑ y, a i j * two a j x y)]
      exact sum_congr rfl fun _ _ => sum_comm
  exact (add_le_add (mul_le_mul_of_nonneg_left (ha.sum_two i) (by positivity : (0:ℝ) ≤ 3 * K))
    he).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
