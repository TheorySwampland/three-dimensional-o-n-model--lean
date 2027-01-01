module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Core

/-! The microscopic support of a predicted reading is disjoint
from the sensors used to read its own key. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Recovery.Layer.Band (domain)
open StatisticalMechanics (move shift)
open Selection.Return.Local.Digit.Hole (ancestor residue residue_mem radius_extent)
open scoped Classical

variable {A : Type} [Fintype A] {m g H L : ℕ} {K : Channel (width m) A}
    {w : List Signal.Mark}
local notation "Y" => shell m g H

open Selection.Return.Local.Digit.Hole (ancestor_index)
open Recovery.Layer.Band.Tree (index_iff)
open Stress.Fixed.Construction.Mesh.Root.Block (index ball)
open MeasureTheory NonGaussian
open StatisticalMechanics (mem_move)
variable {a : Signal.Mark} {x : Site}

theorem core_inside {L : ℕ}
    (hx : x ∈ StatisticalMechanics.move (center 0 L a.1) (box (span m g H a L))) :
    x ∈ region 0 L (district m g H a (H/2)) :=
  Block.mem_region.mpr (core_field (Block.mem_ball.mp hx))

theorem span_positive (m g : ℕ) (hh : 4 ≤ H) (a : Signal.Mark) (L : ℕ) :
    0 < span m g H a L :=
  Nat.lt_of_lt_of_le (Nat.mul_pos
    (Nat.mul_pos (by omega : 0 < H/4) (Block.width_pos _))
    (Block.width_pos _)) (Nat.le_add_right _ _)

theorem span_inside (m g H L : ℕ) (a : Signal.Mark) :
    L ≤ span m g H a L := Nat.le_add_left ..

theorem outside_ball (hc : Meet.Mixing.Interior K)
    (hx : x ∈ Meet.Erase.inputs K (Y a).2 (Y a).1)
    {y : Site} (hy : y ∈ tile 0 L x) :
    y - center 0 L a.1 ∉ box (span m g H a L) := by
  intro ht
  have hz := core_inside ((Block.mem_move_box _ _ _).mpr (mem_box_norm.mp ht))
  have hu := Block.mem_region.mp hz
  rw [Block.mem_tile.mp hy] at hu
  exact inner_clear hc hx hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
