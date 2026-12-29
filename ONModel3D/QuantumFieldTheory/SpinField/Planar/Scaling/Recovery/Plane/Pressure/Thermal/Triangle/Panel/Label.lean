module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Square.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Board
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Whole.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Layer.Definition
import Mathlib.Tactic.FinCases

/-! Change the flat layer indices to an ordered wire of time columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open Scaling.Equator.Loop.Time.Light.Slab
open Balance.Joint.Column.Layer (Face)
open Joint (residueFin)

def face (n : ℕ) (b : ℕ+) : Face n b ≃ Column b n × Column b n where
  toFun f := (fun y => f (0,y), fun y => f (1,y))
  invFun z p := (if p.1 = 0 then z.1 else z.2) p.2
  left_inv := by
    intro f
    funext ⟨k,y⟩
    fin_cases k <;> rfl
  right_inv z := rfl

def wire (n : ℕ) (m b : ℕ+) : Flat.Layer n m b ≃ Wire m (Column b n) :=
  (Equiv.curry (ZMod m.val) (ZMod b.val) (Angular.Bits n)).trans
    ((residueFin m.val).arrowCongr (Equiv.refl (Column b n)))

theorem wire_apply (n : ℕ) (m b : ℕ+) (x : Flat.Layer n m b) (i : Fin m.val) (y : ZMod b.val) :
    wire n m b x i y = x ((residueFin m.val).symm i,y) := rfl

theorem residue_deep (m : ℕ+) : (residueFin m.val).symm (deep m) = -1 := by
  change ((m.val-1 : ℕ) : ZMod m.val) = -1
  apply eq_neg_iff_add_eq_zero.mpr
  have h : m.val-1+1 = m.val := by have := m.pos; omega
  calc
    ((m.val-1 : ℕ) : ZMod m.val) + 1 = ((m.val-1+1 : ℕ) : ZMod m.val) := by
      rw [Nat.cast_add, Nat.cast_one]
    _ = 0 := by rw [h, ZMod.natCast_self]

theorem residue_next (m : ℕ+) (i : Fin m.val) (h : i.val+1 < m.val) :
    (residueFin m.val).symm (i+1) = (residueFin m.val).symm i + 1 := by
  change ((i+1).val : ZMod m.val) = (i.val : ZMod m.val) + 1
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m.val),
    Nat.mod_eq_of_lt h, Nat.cast_add, Nat.cast_one]

theorem residue_ne_last (m : ℕ+) (i : Fin m.val) :
    (residueFin m.val).symm i ≠ -1 ↔ i.val+1 < m.val := by
  rw [← residue_deep, (residueFin m.val).symm.injective.ne_iff, ne_eq, Fin.ext_iff]
  change i.val ≠ m.val-1 ↔ _
  have := i.isLt
  have := m.pos
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
