module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Whole.Equiv
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Layer.Definition
import Mathlib.Tactic.FinCases

/-! The four columns share one transverse circle and meet along four complete seams. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open _root_.Matrix
open Scaling.Equator.Loop.Time.Light.Slab
open Balance.Heat.Board.Pillow.Tile (even odd)
open Pressure.Thermal.Pillow (alternate)
open scoped Classical Kronecker

open Balance.Joint.Column.Layer (bind)

abbrev Rim (y : ℕ+) := Bool × Fin 2 × ZMod y.val
abbrev Side (m y : ℕ+) := Bool × Flat.Section m y

def mate (y : ℕ+) : Rim y ≃ Rim y where
  toFun p := if p.2.1 = 0 then (!p.1,1,p.2.2) else (p.1,0,p.2.2)
  invFun p := if p.2.1 = 0 then (p.1,1,p.2.2) else (!p.1,0,p.2.2)
  left_inv := by
    rintro ⟨t,i,z⟩
    cases t <;> fin_cases i <;> rfl
  right_inv := by
    rintro ⟨t,i,z⟩
    cases t <;> fin_cases i <;> rfl

def pin (m y : ℕ+) (r : Rim y) : Side m y := (r.1,bind m y r.2)

variable (d a y : ℕ+)

abbrev World := Flat.Section (length (alternate d a)) y

def left (p : Side d y) : World d a y :=
  ((offset (alternate d a) (even p.1).val : ZMod (length (alternate d a)).val) + p.2.1.val,p.2.2)

def right (p : Side a y) : World d a y :=
  ((offset (alternate d a) (odd p.1).val : ZMod (length (alternate d a)).val) + p.2.1.val,p.2.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
