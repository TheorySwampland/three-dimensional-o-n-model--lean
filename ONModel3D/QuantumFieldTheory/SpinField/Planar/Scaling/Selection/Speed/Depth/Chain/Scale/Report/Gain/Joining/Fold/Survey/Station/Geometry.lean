module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cluster.Cell

/-! Separate the inner letters and all possible parents outside the reported cell by disjoint neighborhoods in one finite box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction

open Finset Reference Critical
open Stress.Fixed.Construction.Mesh.Root
open Block (width mem_move_box)
open Radial.Magnetic.Word.Cluster (Cell)
open Recovery.Layer.Band.Tree (index_iff combine)
open scoped Classical

variable {a : Cell} {h d N m : ℕ} {S : Finset Site}

theorem rim (a : Cell) (d : ℕ) : Trace.Buffered a.core (a.rim d) d := by
  intro i hi x hx
  have h₁ := (mem_move_box ..).mp hi
  have h₂ := (mem_move_box ..).mp hx
  apply (mem_move_box ..).mpr
  rw [Cell.cost,Nat.cast_add,add_comm,← sub_add_sub_cancel x i a.z]
  exact (norm_add_le ..).trans (add_le_add h₂ h₁)

theorem stays (hc : a.cost h ≤ N) (hz : ‖a.z‖ ≤ (N:ℝ)) :
    a.rim h ⊆ box (2*N) := by
  intro i hi
  apply mem_box_norm.mpr
  rw [two_mul,Nat.cast_add]
  exact le_trans (by rw [sub_add_cancel] : ‖i‖ ≤ ‖i-a.z+a.z‖)
    ((norm_add_le ..).trans (add_le_add (((mem_move_box ..).mp hi).trans
      (Nat.cast_le.mpr hc)) hz))

theorem inset (hd : d ≤ h) (a : Cell) : a.rim d ⊆ a.rim h :=
  map_subset_map.mpr (Critical.Cut.box_subset (Nat.add_le_add_left hd _))

theorem outer (hc : a.cost h ≤ N) (hd : 2*d ≤ h) :
    Trace.Buffered (box N \ a.rim h) (box (2*N) \ a.rim d) d := by
  intro i hi x hx
  obtain ⟨hi,he⟩ := mem_sdiff.mp hi
  have hu := (mem_move_box ..).mp hx
  refine mem_sdiff.mpr ⟨?_,?_⟩
  · have hd' : d ≤ N := by unfold Cell.cost at hc; omega
    apply mem_box_norm.mpr
    rw [two_mul,Nat.cast_add]
    exact le_trans (by rw [sub_add_cancel] : ‖x‖ ≤ ‖x-i+i‖)
      ((norm_add_le ..).trans (add_le_add (hu.trans (Nat.cast_le.mpr hd')) (mem_box_norm.mp hi)))
  intro hh
  apply he
  have ht := (mem_move_box ..).mp hh
  apply (mem_move_box ..).mpr
  have hr : d + a.cost d ≤ a.cost h := by unfold Cell.cost; omega
  refine le_trans ?_ (Nat.cast_le.mpr hr)
  rw [← sub_add_sub_cancel i x a.z,Nat.cast_add]
  refine (norm_add_le ..).trans (add_le_add ?_ ht)
  rwa [norm_sub_rev]

theorem parents (hs : S ⊆ box N) (m : ℕ) (i : ↥S) :
    Block.index 0 m i.val ∈ box N :=
  index_iff.mpr (Critical.Cut.box_subset
    ((Nat.le_mul_of_pos_right _ (Block.width_pos m)).trans
      (Nat.le_add_right (N * width m) m)) (hs i.property))

theorem covered (hs : S ⊆ box N) (m : ℕ) : S ⊆ Block.region 0 m (box (2*N)) :=
  fun i hi => Block.mem_region.mpr (Critical.Cut.box_subset (by omega : N ≤ 2*N)
    (parents hs m ⟨i,hi⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction
end
