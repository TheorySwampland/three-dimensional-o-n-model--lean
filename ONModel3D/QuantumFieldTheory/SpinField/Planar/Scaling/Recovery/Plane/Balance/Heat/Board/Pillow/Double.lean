module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Mirror

/-! The thermal pillow as a doubled layer with reflected bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow

open Pressure.Thermal (Cell)
open Pressure.Thermal.Pillow (Tile shape gluing)

def surface {N : ℕ+} (W H : ZMod N.val → ℕ+) (keep : Finset (Tile N)) :
    Board.Double (Cell (shape W H keep)) where
  side x := x.tile.2
  rev := mirror W H keep
  flip := mirror_side W H keep
  involutive := mirror_involutive W H keep
  step := (gluing W H keep).step
  reverse := step_reflect W H keep
  bridge := step_switch W H keep

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow
end
