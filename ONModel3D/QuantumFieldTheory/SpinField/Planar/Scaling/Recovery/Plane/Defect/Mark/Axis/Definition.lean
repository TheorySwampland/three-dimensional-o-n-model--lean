module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Whole.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Cell

/-! A marked interval with two equally sized margins. The two endpoints
pick out the adjacent positions on either side of the marked block. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Pressure.Thermal
open Pressure.Thermal.Pillow (alternate)

structure Axis (k : ℕ) (d a : ℕ+) where
  pad : ℕ+
  gap : a.val = 2*pad.val
  total : k+1 = d.val+a.val

namespace Axis

variable {k : ℕ} {d a : ℕ+}

def mid (D : Axis k d a) (i : Fin d.val) : Fin (k+1) :=
  ⟨D.pad.val+i.val, by have := D.gap; have := D.total; omega⟩

def edge (D : Axis k d a) (s : Bool) : Fin (k+1) :=
  ⟨if s then D.pad.val+d.val else D.pad.val-1, by
    have := D.gap
    have := D.total
    have := D.pad.pos
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega⟩

def sign (t : Bool) : ZMod 2 := if t then 0 else 1

def orient (t : Bool) (i : Fin (k+1)) : Fin (k+1) := if t then i.rev else i

theorem single_length (D : Axis k d a) {m : ℕ} {A : ℕ+}
    (hN : d.val+A.val = m*(k+1)) :
    (Joint.length (Cell.split d A)).val = m*(k+1) := by
  change (∑ i : ZMod 2, (Cell.split d A i).val) = _
  have hu : (Finset.univ : Finset (ZMod 2)) = {0,1} := by decide
  rw [hu, Finset.sum_insert (by decide : (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2))),
    Finset.sum_singleton]
  rw [D.total] at hN ⊢
  have h0 : Cell.split d A 0 = d := ite_eq_left rfl
  have h1 : Cell.split d A 1 = A := ite_eq_right (by decide)
  exact (congrArg₂ (fun x y : ℕ+ => x.val+y.val) h0 h1).trans hN

theorem square_length (D : Axis k d a) :
    (Joint.length (alternate d a)).val = 2*(k+1) := by
  rw [Joint.length_alternate]
  change 2*d.val+2*a.val = 2*(k+1)
  rw [D.total, Nat.mul_add]

end Axis
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
end
