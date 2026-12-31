module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Valid

/-! Numbering the singletons and chains separately retains exactly the items of a legal family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree

open Finset
open Diagram (Shape Data Branch BranchInside)
open scoped Classical

variable {A B : ℝ} {σ : Shape} {x : Data σ}

def data (w : Family) := draw (kinds w) w.2

theorem item_draw (w : Family) (i : Branch (form (kinds w))) :
    item (data w) i = w.2 (owner (kinds w) (Diagram.first i)) := by
  cases i with
  | inl i =>
    have hm := pick_single (kinds w) i
    let j := pick (single (kinds w)) i
    change Sum.inl (w.2 j).pin = (w.2 j : Item)
    change (w.2 j).marks = 0 at hm
    cases he : w.2 j with
    | inl y => rfl
    | inr y => rw [he] at hm; exact (Nat.succ_ne_zero _ hm).elim
  | inr i =>
    have hm := pick_chained (kinds w) i
    let j := pick (chained (kinds w)) i
    change Sum.inr ((w.2 j).seat.1,(w.2 j).seat.2,(w.2 j).marks - 1) = (w.2 j : Item)
    change (w.2 j).marks ≠ 0 at hm
    cases he : w.2 j with
    | inl y => exact (hm ((congrArg Item.marks he).trans rfl)).elim
    | inr y => rfl

theorem item_injective {w : Family} (hA : 1 ≤ A) (hB : 1 ≤ B) (hw : Legal A B w.2) :
    Function.Injective (item (data w)) := by
  intro i j h
  rw [item_draw,item_draw] at h
  have hr (k : Branch (form (kinds w))) : rank (kinds w) (Diagram.first k) = 0 := by cases k <;> rfl
  have hh := owner_injective (injective hA hB hw h) ((hr i).trans (hr j).symm)
  simpa only [Diagram.branch_first] using congrArg Diagram.branch hh

theorem pick_onto {n : ℕ} {i : Fin n} (s : Finset (Fin n)) (hi : i ∈ s) :
    ∃ j, pick s j = i := by
  have he : univ.image (pick s) = s := s.image_orderEmbOfFin_univ rfl
  simpa only [mem_image,mem_univ,true_and] using (he.symm ▸ hi : i ∈ univ.image (pick s))

theorem owner_first {n : ℕ} (P : Fin n → ℕ) (i : Fin n) :
    ∃ j : Branch (form P), owner P (Diagram.first j) = i := by
  by_cases hi : P i = 0
  · obtain ⟨j,hj⟩ := pick_onto (single P) (i := i) (mem_filter.mpr ⟨mem_univ _,hi⟩)
    exact ⟨.inl j,hj⟩
  obtain ⟨j,hj⟩ := pick_onto (chained P) (i := i) (mem_filter.mpr ⟨mem_univ _,hi⟩)
  exact ⟨.inr j,hj⟩

theorem items_draw (w : Family) : items (data w) = nodes w := by
  ext i
  rw [mem_nodes,mem_items]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨_,(item_draw _ _).symm⟩
  rintro ⟨k,rfl⟩
  obtain ⟨j,hj⟩ := owner_first (kinds w) k
  exact ⟨j,(item_draw w j).trans (congrArg w.2 hj)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree
end
