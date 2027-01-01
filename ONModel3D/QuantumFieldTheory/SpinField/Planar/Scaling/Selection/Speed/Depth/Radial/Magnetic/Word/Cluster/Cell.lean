module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Ancestry

/-! Bundle neighboring cells before exposing fine letters. The radius including the outer collar is additive under a merge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cluster

open Critical StatisticalMechanics Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width mem_move_box)
open scoped Classical

structure Cell where
  z : Site
  r : ℕ

namespace Cell

def cost (h : ℕ) (a : Cell) := a.r + h
def rim (h : ℕ) (a : Cell) := StatisticalMechanics.move a.z (box (a.cost h))
def core (a : Cell) := StatisticalMechanics.move a.z (box a.r)
def merge (a b : Cell) (h : ℕ) (x : Site) : Cell :=
  ⟨a.z+b.z-x,a.r+b.r+h⟩

variable {h : ℕ} {a b : Cell} {x y : Site}

theorem core_subset (a : Cell) (h : ℕ) : a.core ⊆ a.rim h := by
  intro x hx
  exact (mem_move_box ..).mpr (((mem_move_box ..).mp hx).trans
    (Nat.cast_le.mpr (Nat.le_add_right ..)))

theorem merge_cost (a b : Cell) (h : ℕ) (x : Site) :
    (a.merge b h x).cost h = a.cost h + b.cost h := by
  unfold cost merge
  dsimp
  omega

theorem merge_left (hx : x ∈ b.rim h) : a.core ⊆ (a.merge b h x).core := by
  intro y hy
  have hb := (mem_move_box ..).mp hx
  have ha := (mem_move_box ..).mp hy
  apply (mem_move_box ..).mpr
  have he : y - (a.merge b h x).z = y-a.z+(x-b.z) := by
    simp only [merge]
    abel
  rw [he]
  exact (norm_add_le ..).trans ((add_le_add ha hb).trans_eq (by
    simp only [merge,cost,Nat.cast_add,add_assoc]))

theorem merge_right (hx : x ∈ a.rim h) : b.core ⊆ (a.merge b h x).core := by
  rw [show a.merge b h x = b.merge a h x by simp only [merge,add_comm a.z,add_comm a.r]]
  exact merge_left hx

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cluster
end
