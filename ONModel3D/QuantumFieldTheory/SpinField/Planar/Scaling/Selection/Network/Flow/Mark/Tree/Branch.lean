module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Solution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Forest

/-! Identify a branch with the protected item represented by its complete chain of nodes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree

open Finset
open Diagram (Shape Data Branch BranchInside)
open scoped Classical

variable {A B : ℝ} {σ : Shape} {x : Data σ}

def item (x : Data σ) : Branch σ → Item
  | .inl i => .inl (x.1 i)
  | .inr i => .inr ((x.2 i).1,(x.2 i).2,σ.2.2 i)

def items (x : Data σ) := univ.image (item x)

theorem mem_items {i : Item} : i ∈ items x ↔ ∃ j, item x j = i := by
  simp [items]

theorem item_center (i : Branch σ) :
    (item x i).center = Diagram.center x (Diagram.first i) := by cases i <;> rfl

theorem item_outer (i : Branch σ) :
    A * (item x i).last B = Diagram.outer A B x i := by cases i <;> rfl

theorem item_hole (i : Branch σ) : (item x i).hole A = Diagram.innerRadius A B x i := by
  cases i with
  | inl i => rfl
  | inr i =>
    change (x.2 i).2.val / A = (x.2 i).2.val * B^0 / A
    rw [pow_zero,mul_one]

theorem item_within (i j : Branch σ) :
    Within A B (item x i) (item x j) ↔ BranchInside A B x i j := by
  rw [Within,item_center,item_center,item_outer,item_hole (B := B)]
  rfl

theorem item_parent (p : Option (Branch σ)) (j : Branch σ) :
    parent A B (items x) (p.map (item x)) (item x j) ↔
      Diagram.Forest.IsParent A B x univ p j := by
  have hm (i : Branch σ) : item x i ∈ items x := mem_items.mpr ⟨i,rfl⟩
  cases p with
  | none =>
    constructor
    · intro h i _ hi
      exact h _ (hm i) ((item_within _ _).mpr hi)
    intro h y hy hjy
    obtain ⟨i,rfl⟩ := mem_items.mp hy
    exact h i (mem_univ _) ((item_within _ _).mp hjy)
  | some i =>
    constructor
    · exact fun h => ⟨mem_univ _,(item_within _ _).mp h.2.1,
        fun k _ hjk hki => h.2.2 _ (hm k) ((item_within _ _).mpr hjk) ((item_within _ _).mpr hki)⟩
    intro h
    refine ⟨hm i,(item_within _ _).mpr h.2.1,?_⟩
    intro y hy hjy hyi
    obtain ⟨k,rfl⟩ := mem_items.mp hy
    exact h.2.2 _ (mem_univ _) ((item_within _ _).mp hjy) ((item_within _ _).mp hyi)

theorem item_children (p : Option (Branch σ)) :
    children A B (items x) (p.map (item x)) =
      (Diagram.Forest.children A B x univ p).image (item x) := by
  ext y
  rw [mem_children,mem_items,mem_image]
  constructor
  · rintro ⟨⟨i,rfl⟩,hi⟩
    exact ⟨i,Diagram.Forest.mem_children.mpr ⟨mem_univ _,(item_parent _ _).mp hi⟩,rfl⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨⟨i,rfl⟩,(item_parent _ _).mpr (Diagram.Forest.mem_children.mp hi).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree
end
