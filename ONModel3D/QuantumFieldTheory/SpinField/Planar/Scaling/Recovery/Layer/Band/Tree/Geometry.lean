module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Panel
public import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic.Ring

/-! Flattening two nested odd cubes. Every letter, including those
on a face, belongs to exactly one subcube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree

open Stress.Fixed.Construction.Mesh.Root
open Block (width tile center index)
open Letter (Word)
open Critical StatisticalMechanics

def combine (m r : ℕ) := m * width r + r

theorem width_combine (m r : ℕ) : width (combine m r) = width r * width m := by
  unfold combine width
  ring

theorem combine_assoc (m r L : ℕ) :
    combine (combine m r) L = combine m (combine r L) := by
  change _ = m * width (combine r L) + combine r L
  rw [width_combine]
  unfold combine
  ring

theorem tile_combine (c : Site) (L r : ℕ) (i : Site) :
    tile c (combine r L) i = Block.ball c L (width r • i) r := by
  rw [tile,Block.ball,center,center,width_combine,mul_smul]
  rfl

variable {m r L n : ℕ} {j x : Site}

def child (r : ℕ) (i : Site) (d : ↥(box r)) : Site := width r • i + d.val

theorem child_mem (r : ℕ) (i : Site) (d : ↥(box r)) :
    child r i d ∈ tile 0 r i := by
  rw [tile,center,zero_add,child,mem_move]
  exact d.property

theorem child_subset (c : Site) (L r : ℕ) (i : Site) (d : ↥(box r)) :
    tile c L (child r i d) ⊆ tile c (combine r L) i := by
  intro x hx
  rw [tile_combine,Block.mem_ball,Block.mem_tile.mp hx,child,mem_move]
  exact d.property

theorem index_iff : index 0 r x ∈ box m ↔ x ∈ box (combine m r) := by
  have he := Block.mem_ball (c := 0) (L := r) (v := 0) (x := x) (m := m)
  simpa only [Block.ball,combine,center,smul_zero,add_zero,Block.mem_move_box,
    sub_zero,mem_box_norm] using he.symm

def offset (r : ℕ) (x : Site) : ↥(box r) :=
  ⟨x - width r • index 0 r x,by
    have h := Block.index_mem 0 r x
    rw [tile,Block.mem_move_box,center,zero_add] at h
    exact mem_box_norm.mpr h⟩

def grid (m r : ℕ) : ↥(box m) × ↥(box r) ≃ ↥(box (combine m r)) where
  toFun p := ⟨child r p.1.val p.2,index_iff.mp (by
    rw [Block.mem_tile.mp (child_mem r p.1.val p.2)]
    exact p.1.property)⟩
  invFun i := (⟨index 0 r i.val,index_iff.mpr i.property⟩,offset r i.val)
  left_inv := by
    rintro ⟨i,d⟩
    have he := Block.mem_tile.mp (child_mem r i.val d)
    refine Prod.ext (Subtype.ext he) (Subtype.ext ?_)
    change child r i.val d - width r • index 0 r (child r i.val d) = d.val
    rw [he,child,add_sub_cancel_left]
  right_inv := by
    intro i
    exact Subtype.ext (add_sub_cancel _ _)

def radius (k r : ℕ) := k ⌈/⌉ width r + 1

theorem radius_cover (k r : ℕ) : k ≤ combine (radius k r) r := by
  rw [combine,mul_comm]
  have h := (ceilDiv_le_iff_le_mul (Block.width_pos r)).mp
    (show k ⌈/⌉ width r ≤ radius k r from Nat.le_succ _)
  exact h.trans (Nat.le_add_right _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree
end
