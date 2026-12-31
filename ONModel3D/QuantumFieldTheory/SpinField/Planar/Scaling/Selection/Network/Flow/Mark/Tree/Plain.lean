module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Hole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Word

/-! A collection of plain legs has no descendants. An insertion can never be inside one of its items. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree

open Finset
open QFTInfra.Foundation (radius)
open scoped Classical

variable {A B : ℝ} {s t : Finset Item} {i j k : Item}

variable {w : Family}

theorem plain_nodes (hp : Plain w) (hi : i ∈ nodes w) : ∃ z, i = Sum.inl z := by
  obtain ⟨j,rfl⟩ := mem_nodes.mp hi
  have hh := hp j
  cases he : w.2 j with
  | inl z => exact ⟨_,rfl⟩
  | inr z => rw [he] at hh; exact (Nat.succ_ne_zero _ hh).elim

theorem plain_clear (A : ℝ) (hp : Plain w) (i : Item) (hi : i ∈ nodes w) : ¬ Surround A i := by
  obtain ⟨z,rfl⟩ := plain_nodes hp hi
  exact (add_nonneg (Real.sqrt_nonneg _) zero_le_one).not_gt

theorem no_inside (hA : 1 ≤ A) (hB : 1 ≤ B) (hp : Plain w)
    (i j : Item) (hj : j ∈ nodes w) : ¬Within A B i j := by
  obtain ⟨z,rfl⟩ := plain_nodes hp hj
  exact (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (zero_le_one.trans hA) (i.last_pos hB).le)).not_gt

variable {J : Type} [CommRing J] {R : Item → Space J → Space J}

theorem evaluates_plain (hA : 1 ≤ A) (hB : 1 ≤ B) (hp : Plain w)
    (hw : Legal A B w.2) (hR : ∀ z, R (.inl z) 1 = token J z) :
    Evaluates A B R (nodes w) (word J w) := by
  have he : (∏ i ∈ nodes w, R i 1) = word J w := by
    rw [nodes,prod_image (injective hA hB hw).injOn,word]
    refine prod_congr rfl fun i _ => ?_
    obtain ⟨z,hz⟩ := plain_nodes hp (i := w.2 i) (mem_nodes.mpr ⟨i,rfl⟩)
    rw [hz,hR]
    rfl
  rw [← he]
  exact flat R fun i _ => no_inside hA hB hp i

theorem nodes_leaf (x : Leg) :
    nodes (leaf ((x.1,x.2.1),x.2.2)) = {Sum.inl x} := by
  ext i
  simp [mem_nodes,leaf,eq_comm]

theorem plain_leaf (x : Leg) : Plain (leaf ((x.1,x.2.1),x.2.2)) := fun _ => rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree
end
