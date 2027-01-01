module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cluster.Assemble

/-! The projected collar of a thick cell fits inside a parent core of the original radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cluster

open Critical StatisticalMechanics Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width mem_move_box)
open scoped Classical

variable {s t : Finset Cell} {h : ℕ} {W : Finset Site} {a b : Cell} {x : Site}

variable {m : ℕ}

def Cell.parent (m : ℕ) (a : Cell) : Cell := ⟨Block.index 0 m a.z,a.r⟩

theorem Cell.projects (hm : 1 ≤ m) (ha : h ≤ a.r) (hx : x ∈ a.rim h) :
    Block.index 0 m x ∈ (a.parent m).core := by
  have hi := (mem_move_box ..).mp (Block.index_mem 0 m a.z)
  apply Block.mem_ball.mp
  rw [Block.ball,mem_move_box]
  refine (norm_sub_le_norm_sub_add_norm_sub x a.z _).trans
    ((add_le_add ((mem_move_box ..).mp hx) hi).trans ?_)
  rw [← Nat.cast_add]
  refine Nat.cast_le.mpr (Nat.add_le_add_right ?_ _)
  exact (show a.cost h ≤ a.r*2 by unfold cost; omega).trans
    (Nat.mul_le_mul_left _ (by unfold width; omega))

def rings (h : ℕ) (s : Finset Cell) := s.biUnion (Cell.rim h)

theorem parent_cover (hm : 1 ≤ m) (hs : thick h s) :
    (rings h s).image (Block.index 0 m) ⊆ cover (s.image (Cell.parent m)) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨a,ha,hj⟩ := mem_biUnion.mp hj
  exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ ha,Cell.projects hm (hs a ha) hj⟩

theorem parent_cost (m h : ℕ) (s : Finset Cell) :
    cost h (s.image (Cell.parent m)) ≤ cost h s :=
  sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cluster
end
