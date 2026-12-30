module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Split.Height
import Mathlib.Tactic.Ring

/-! A complete projection cell of the parent is a complete
projection cell of a child when the finer subdivision is divisible
by the number of children along each axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Split

open MeasureTheory StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Recovery.Layer.Band.Tree (combine child child_mem offset)
open Recovery.Letter.Piece (Index Row Heights cell room)

variable {q r g n L : ℕ} {c i : Site}

def renameIndex {a b : ℕ} (h : a = b) : Index a ≃ Index b :=
  Equiv.cast (congrArg Index h)

private theorem room_rename {a b : ℕ} (h : a = b) (x : Index a) :
    room c L i (renameIndex h x) = room c L i x := by
  subst b
  rfl

theorem width_order (q : ℕ) (hr : r = width g * n) : width g * (q*n) = q*r := by
  rw [hr]
  ring

def divide (q : ℕ) (hr : r = width g * n) : ↥(box g) × Row q n ≃ Row q r :=
  (((digit g).prodCongr (pairIndex q n)).trans (pairIndex (width g) (q*n))).trans
    ((renameIndex (width_order q hr)).trans (pairIndex q r).symm)

theorem divide_cell (hr : r = width g * n) (b : ↥(box g)) (j : Row q n) :
    cell c (combine g L) i (divide q hr (b,j)) = cell c L (child g i b) j := by
  have h (j : Row q r) :
      cell c (combine g L) i j = room c (combine g L) i (pairIndex q r j) :=
    cell_pair j.1 j.2
  rw [h]
  unfold divide
  simp only [Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,Equiv.apply_symm_apply]
  rw [room_rename,room_child]
  exact (cell_pair j.1 j.2).symm

theorem offset_child (g : ℕ) (i : Site) (b : ↥(box g)) :
    offset g (child g i b) = b := by
  refine Subtype.ext ?_
  change child g i b - width g • Block.index 0 g (child g i b) = b.val
  rw [Block.mem_tile.mp (child_mem g i b),child,add_sub_cancel_left]

def part (hr : r = width g * n) (w : Site → Heights q) (i : Site) (j : Row q n) : unitInterval :=
  w (Block.index 0 g i) (divide q hr (offset g i,j)).1

theorem part_child (hr : r = width g * n) (w : Site → Heights q) (b : ↥(box g)) (j : Row q n) :
    part hr w (child g i b) j = w i (divide q hr (b,j)).1 := by
  rw [part,Block.mem_tile.mp (child_mem g i b),offset_child]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Split
end
