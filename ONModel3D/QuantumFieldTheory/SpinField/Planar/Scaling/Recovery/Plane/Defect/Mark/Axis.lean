module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Axis.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Rect

/-! The marked interior and its adjacent sites use the same periodic
coordinates in the cell and tile descriptions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark.Axis

open Pressure.Thermal
open Pressure.Thermal.Pillow (alternate alternate_zero alternate_one alternate_two)
open Balance.Heat.Board
open Balance.Heat.Board.Pillow
open Scaling.Equator.Loop.Time.Light.Slab

variable {k : ℕ} {d a : ℕ+} (D : Axis k d a)

private theorem cast_period {m x y : ℕ} (h : y = x+m) :
    (x : ZMod m) = (y : ZMod m) := by
  rw [h, Nat.cast_add, ZMod.natCast_self, add_zero]

private theorem split_offset (d A : ℕ+) :
    Joint.offset (Cell.split d A) (1 : ZMod 2).val = d.val := by
  change (∑ i ∈ Finset.range 1, (Cell.split d A (i : ZMod 2)).val) = _
  rw [Finset.sum_range_one]
  exact congrArg (fun r : ℕ+ => r.val) (show Cell.split d A 0 = d from ite_eq_left rfl)

private theorem even_offset (d a : ℕ+) (t : Bool) :
    Joint.offset (alternate d a) (Tile.even t).val = if t then d.val+a.val else 0 := by
  cases t
  · rfl
  · change (∑ i ∈ Finset.range 2, (alternate d a i).val) = d.val+a.val
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    change (alternate d a 0).val+(alternate d a 1).val = _
    rw [alternate_zero, alternate_one]

private theorem odd_offset (d a : ℕ+) (t : Bool) :
    Joint.offset (alternate d a) (Tile.odd t).val = if t then d.val+a.val+d.val else d.val := by
  cases t
  · change (∑ i ∈ Finset.range 1, (alternate d a i).val) = d.val
    rw [Finset.sum_range_one]
    exact congrArg (fun r : ℕ+ => r.val) (alternate_zero d a)
  · change (∑ i ∈ Finset.range 3, (alternate d a i).val) = d.val+a.val+d.val
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    change (alternate d a 0).val+(alternate d a 1).val+(alternate d a 2).val = _
    rw [alternate_zero, alternate_one, alternate_two]

theorem single_mid {m : ℕ} [NeZero m] (A : ℕ+) (i : Fin d.val) :
    Chess.cell m (k+1) (0, D.mid i) =
      (D.pad.val : ZMod (m*(k+1))) +
        (Joint.offset (Cell.split d A) (0 : ZMod 2).val : ZMod (m*(k+1))) +
        (i.val : ZMod (m*(k+1))) := by
  rw [Chess.cell_cast]
  simp only [ZMod.val_zero, mul_zero, zero_add, Joint.offset, Finset.range_zero,
    Finset.sum_empty, Nat.cast_zero, add_zero]
  exact Nat.cast_add D.pad.val i.val

theorem single_edge {m : ℕ} [NeZero m] {A : ℕ+}
    (hN : d.val+A.val = m*(k+1)) (s : Bool) :
    Chess.cell m (k+1) (0, D.edge s) =
      (D.pad.val : ZMod (m*(k+1))) +
        (Joint.offset (Cell.split d A) (1 : ZMod 2).val : ZMod (m*(k+1))) +
        ((Space.endpoint A (!s)).val : ZMod (m*(k+1))) := by
  rw [Chess.cell_cast, split_offset, ← Nat.cast_add, ← Nat.cast_add]
  cases s
  · apply cast_period
    have hp := D.pad.pos
    have hA := A.pos
    simp [edge, Space.endpoint, Fin.val_rev]
    omega
  · apply congrArg (fun q : ℕ => (q : ZMod (m*(k+1))))
    simp [edge, Space.endpoint]

theorem square_mid (t : Bool) (i : Fin d.val) :
    Chess.cell 2 (k+1) (sign t, orient t (D.mid i)) =
      ((k+1+D.pad.val : ℕ) : ZMod (2*(k+1))) +
        (Joint.offset (alternate d a) (Tile.even t).val : ZMod (2*(k+1))) +
        ((Tile.turn t d a i).val : ZMod (2*(k+1))) := by
  rw [Chess.cell_cast, even_offset, ← Nat.cast_add, ← Nat.cast_add]
  have htotal := D.total
  have hgap := D.gap
  have hi := i.isLt
  cases t
  · apply congrArg (fun q : ℕ => (q : ZMod (2*(k+1))))
    simp [sign, orient, mid, show (1 : ZMod 2).val = 1 by decide]
    omega
  · apply cast_period
    simp [sign, orient, mid, Fin.val_rev]
    omega

theorem square_edge (t s : Bool) :
    Chess.cell 2 (k+1) (sign t, orient t (D.edge s)) =
      ((k+1+D.pad.val : ℕ) : ZMod (2*(k+1))) +
        (Joint.offset (alternate d a) (Tile.odd (!s)).val : ZMod (2*(k+1))) +
        ((Tile.turnOdd (!s) d a (Space.endpoint a t)).val : ZMod (2*(k+1))) := by
  rw [Chess.cell_cast, odd_offset, ← Nat.cast_add, ← Nat.cast_add]
  have htotal := D.total
  have hgap := D.gap
  have hp := D.pad.pos
  cases t <;> cases s
  · apply cast_period
    simp [sign, orient, edge, Space.endpoint, Fin.val_rev, show (1 : ZMod 2).val = 1 by decide]
    omega
  · apply congrArg (fun q : ℕ => (q : ZMod (2*(k+1))))
    simp [sign, orient, edge, Space.endpoint, show (1 : ZMod 2).val = 1 by decide]
    omega
  · apply cast_period
    simp [sign, orient, edge, Space.endpoint, Fin.val_rev]
    omega
  · apply cast_period
    simp [sign, orient, edge, Space.endpoint, Fin.val_rev]
    omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark.Axis
end
