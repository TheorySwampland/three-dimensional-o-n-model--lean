module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Family
import Mathlib.Tactic.Linarith

/-! Use the actual finite set of protected items as branch names. This makes joins and changes of order independent of the numbering. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree

open Finset
open QFTInfra.Foundation (radius)
open scoped Classical

variable {A B : ℝ} {s t : Finset Item} {i j k : Item}

def nodes (w : Family) : Finset Item := univ.image w.2

theorem mem_nodes {w : Family} : i ∈ nodes w ↔ ∃ j, w.2 j = i := by
  simp [nodes]

theorem nodes_join (v w : Family) : nodes (join v w) = nodes v ∪ nodes w := by
  ext i
  rw [mem_nodes,mem_union,mem_nodes,mem_nodes]
  constructor
  · rintro ⟨k,rfl⟩
    cases k using Fin.addCases with
    | left k => exact Or.inl ⟨k,(Fin.append_left _ _ _).symm⟩
    | right k => exact Or.inr ⟨k,(Fin.append_right _ _ _).symm⟩
  rintro (⟨k,rfl⟩ | ⟨k,rfl⟩)
  · exact ⟨k.castAdd w.1,Fin.append_left _ _ _⟩
  exact ⟨k.natAdd v.1,Fin.append_right _ _ _⟩

theorem hole_bound (hA : 1 ≤ A) (hB : 1 ≤ B) (i : Item) : i.hole A ≤ A * i.last B :=
  (i.hole_le hA).trans ((i.first_le hB).trans (le_mul_of_one_le_left (i.last_pos hB).le hA))

theorem smaller (hA : 1 ≤ A) (hB : 1 ≤ B) (h : Within A B i j) :
    A * i.last B < A * j.last B :=
  lt_of_le_of_lt (le_add_of_nonneg_left (show 0 ≤ radius (i.center-j.center) from Real.sqrt_nonneg _))
    (h.trans_le (hole_bound hA hB j))

theorem nested (hA : 1 ≤ A) (hB : 1 ≤ B) (h : Within A B i j) (h' : Within A B j k) :
    Within A B i k := by
  have he := dist_triangle (Volume.center i.center) (Volume.center j.center) (Volume.center k.center)
  simp only [Volume.dist_center] at he
  unfold Within at *
  linarith only [h,h',he,hole_bound hA hB j]

theorem free_irrefl (hA : 1 ≤ A) (hB : 1 ≤ B) (i : Item) : ¬Free A B i i := by
  have hn (h : Within A B i i) := lt_irrefl _ (smaller hA hB h)
  intro h
  rcases h with h|h|h
  · have hp := mul_pos (zero_lt_one.trans_le hA) (i.last_pos hB)
    rw [Apart,sub_self] at h
    have hz : radius (0 : QFTInfra.Foundation.Point 2) = 0 := by simp [radius]
    linarith only [hp,h,hz]
  · exact hn h
  exact hn h

theorem injective {w : Family} (hA : 1 ≤ A) (hB : 1 ≤ B) (hw : Legal A B w.2) :
    Function.Injective w.2 := by
  intro i j hij
  by_contra h
  have hh : Free A B (w.2 i) (w.2 j) := hw h
  rw [hij] at hh
  exact free_irrefl hA hB _ hh

def parent (A B : ℝ) (s : Finset Item) (p : Option Item) (j : Item) : Prop :=
  match p with
  | none => ∀ i ∈ s, ¬ Within A B j i
  | some i => i ∈ s ∧ Within A B j i ∧ ∀ k ∈ s, Within A B j k → ¬ Within A B k i

def children (A B : ℝ) (s : Finset Item) (p : Option Item) : Finset Item :=
  s.filter (parent A B s p)

theorem mem_children {p : Option Item} :
    i ∈ children A B s p ↔ i ∈ s ∧ parent A B s p i := mem_filter

theorem child_inside (h : i ∈ children A B s (some j)) : Within A B i j :=
  (mem_children.mp h).2.2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree
end
