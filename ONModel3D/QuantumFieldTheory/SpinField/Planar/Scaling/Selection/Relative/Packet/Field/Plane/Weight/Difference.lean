module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Weight.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The difference of two translates is supported on their union.
Its squared sum is twice the loss of overlap under translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Finset

namespace Weight

def overlap (L : ℕ) (j : ℤ) := ∑ m ∈ support L, weight L m * weight L (m-j)

private def window (L : ℕ) (j : ℤ) :=
  support L ∪ (support L).image (fun m => m+j)

private theorem size (L : ℕ) (j : ℤ) : ((window L j).card : ℝ) ≤ 4 * (L:ℝ) := by
  have hc : (support L).card = 2*L := by
    rw [support,Int.card_Icc]
    omega
  have hu := (card_union_le (support L) ((support L).image (fun m => m+j))).trans
    (Nat.add_le_add_left card_image_le _)
  rw [hc] at hu
  exact_mod_cast (show (window L j).card ≤ 4*L by unfold window; omega)

private theorem difference (L : ℕ) (m j : ℤ) :
    |weight L m - weight L (m-j)| ≤ |(j:ℝ)| / (L:ℝ) := by
  have ha : |((m:ℝ)-1/2) - ((↑(m-j):ℝ)-1/2)| = |(j:ℝ)| := by
    rw [Int.cast_sub,sub_sub_sub_cancel_right,sub_sub_cancel]
  rw [weight,weight]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self,abs_zero]
    exact div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  · rw [sub_sub_sub_cancel_left,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg L : 0 ≤ (L:ℝ)),
      abs_sub_comm]
    exact div_le_div_of_nonneg_right ((abs_abs_sub_abs_le _ _).trans_eq ha) (Nat.cast_nonneg _)

private theorem square_shift {L : ℕ} (h : 0 < L) (j : ℤ) :
    (∑ m ∈ window L j, weight L (m-j)^2) = overlap L 0 := by
  let S := (support L).image (fun m => m+j)
  have hs : S ⊆ window L j := subset_union_right
  rw [← sum_subset hs (f := fun m => weight L (m-j)^2) ?_]
  · unfold S
    rw [sum_image (fun _ _ _ _ h' => add_right_cancel h'),overlap]
    simp [sq]
  · intro m _ hm
    have hn : m-j ∉ support L := fun hn => hm (mem_image.mpr ⟨m-j,hn,sub_add_cancel _ _⟩)
    rw [weight_outside h hn,zero_pow (by decide : 2 ≠ 0)]

private theorem covered {L : ℕ} (h : 0 < L) (j k : ℤ) :
    (∑ m ∈ window L j, weight L m * weight L (m-k)) = overlap L k := by
  refine (sum_subset subset_union_left ?_).symm
  intro m _ hm
  rw [weight_outside h hm,zero_mul]

theorem overlap_bound {L : ℕ} (h : 0 < L) (j : ℤ) :
    2 * (overlap L 0 - overlap L j) ≤ 4 * (j:ℝ)^2 / L := by
  have he : 2 * (overlap L 0 - overlap L j) =
      ∑ m ∈ window L j, (weight L m - weight L (m-j))^2 := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib, mul_assoc,← mul_sum,square_shift h j,
      covered h j j]
    have hx := covered h j 0
    simp only [sub_zero,← sq] at hx
    linarith only [hx]
  rw [he]
  refine (sum_le_sum (s := window L j) (g := fun _ => (|(j:ℝ)| / (L:ℝ))^2)
    fun m _ => ?_).trans ?_
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (difference L m j) 2
  · rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (size L j) (sq_nonneg _)).trans_eq ?_
    have hl : 0 < (L:ℝ) := by exact_mod_cast h
    rw [div_pow,sq_abs]
    field_simp

end Weight

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
