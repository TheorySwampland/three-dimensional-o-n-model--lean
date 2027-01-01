module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cluster.Cell

/-! Each collision of two outer collars strictly reduces the number of cells while covering the same required sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cluster

open Critical StatisticalMechanics Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width mem_move_box)
open scoped Classical

variable {s t : Finset Cell} {h : ℕ} {W : Finset Site} {a b : Cell} {x : Site}

def cover (s : Finset Cell) := s.biUnion Cell.core
def cost (h : ℕ) (s : Finset Cell) := ∑ a ∈ s, a.cost h
def touches (s : Finset Cell) (W : Finset Site) := ∀ a ∈ s, ∃ x ∈ W, x ∈ a.core
def clear (h : ℕ) (s : Finset Cell) :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (a.rim h) (b.rim h)

def replace (s : Finset Cell) (a b : Cell) (h : ℕ) (x : Site) :=
  insert (a.merge b h x) ((s.erase a).erase b)

theorem replace_card (ha : a ∈ s) (hb : b ∈ s) (he : a ≠ b) :
    (replace s a b h x).card < s.card := by
  have hb' : b ∈ s.erase a := mem_erase.mpr ⟨he.symm,hb⟩
  exact (card_insert_le ..).trans_lt (by rw [card_erase_add_one hb']; exact card_erase_lt_of_mem ha)

theorem replace_cost (ha : a ∈ s) (hb : b ∈ s) (he : a ≠ b) :
    cost h (replace s a b h x) ≤ cost h s := by
  have hb' : b ∈ s.erase a := mem_erase.mpr ⟨he.symm,hb⟩
  unfold cost replace
  have hi := sum_erase_add _ (fun a : Cell => a.cost h) ha
  have hj := sum_erase_add _ (fun a : Cell => a.cost h) hb'
  by_cases ht : a.merge b h x ∈ (s.erase a).erase b
  · rw [insert_eq_of_mem ht]
    omega
  rw [sum_insert ht,Cell.merge_cost]
  omega

theorem replace_cover (ha : x ∈ a.rim h) (hb : x ∈ b.rim h) :
    cover s ⊆ cover (replace s a b h x) := by
  intro y hy
  obtain ⟨d,hd,hy⟩ := mem_biUnion.mp hy
  apply mem_biUnion.mpr
  by_cases he : d = a
  · subst d
    exact ⟨_,mem_insert_self ..,Cell.merge_left hb hy⟩
  by_cases hf : d = b
  · subst d
    exact ⟨_,mem_insert_self ..,Cell.merge_right ha hy⟩
  exact ⟨d,mem_insert_of_mem (mem_erase.mpr ⟨hf,mem_erase.mpr ⟨he,hd⟩⟩),hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cluster
end
