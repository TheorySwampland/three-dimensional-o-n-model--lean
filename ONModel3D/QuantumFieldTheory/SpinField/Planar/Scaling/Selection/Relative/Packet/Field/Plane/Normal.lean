module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Weight.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Pair the two normal half-layers across the physical midpoint.
The positive layers meeting a tube of depth n cost at most n. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Finset

def positive (L : ℕ) := (support L).filter (fun m => 1 ≤ m)
def negative (L : ℕ) := (support L).filter (fun m => m ≤ 0)

theorem positive_mem {L : ℕ} {m : ℤ} :
    m ∈ positive L ↔ m ∈ support L ∧ 1 ≤ m := mem_filter

theorem negative_mem {L : ℕ} {m : ℤ} :
    m ∈ negative L ↔ m ∈ support L ∧ m ≤ 0 := mem_filter

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem split (L : ℕ) (F : ℤ → E) :
    (∑ m ∈ support L, weight L m • F m) =
      (∑ m ∈ positive L, weight L m • F m) + ∑ m ∈ negative L, weight L m • F m := by
  have hn : negative L = (support L).filter (fun m => ¬ 1 ≤ m) := by
    apply filter_congr
    intro m _
    omega
  rw [positive,hn]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem mirror (L : ℕ) (F : ℤ → E) :
    (∑ m ∈ negative L, weight L m • F m) =
      ∑ m ∈ positive L, weight L m • F (1-m) := by
  refine sum_bij' (fun m _ => 1-m) (fun m _ => 1-m) ?_ ?_
    (fun _ _ => sub_sub_cancel _ _) (fun _ _ => sub_sub_cancel _ _) ?_
  · simp only [positive_mem,negative_mem,support,mem_Icc]
    intros
    omega
  · simp only [positive_mem,negative_mem,support,mem_Icc]
    intros
    omega
  · intro m _
    rw [weight_reflect,sub_sub_cancel]

theorem weight_sum_le (L n : ℕ) :
    (∑ m ∈ positive L with m ≤ (n:ℤ), weight L m) ≤ (n:ℝ) := by
  have hs : (positive L).filter (fun m => m ≤ (n:ℤ)) ⊆ Finset.Icc (1:ℤ) n :=
    fun m hm => mem_Icc.mpr ⟨(positive_mem.mp (mem_filter.mp hm).1).2,(mem_filter.mp hm).2⟩
  refine (sum_le_sum (fun m _ => weight_le_one L m)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_le_card hs).trans_eq (by rw [Int.card_Icc]; omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
