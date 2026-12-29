module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Square

/-! Read the marked rectangle and the four adjacent exterior lines
from a local cell of the doubled field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Balance.Heat.Board.Space
open Scaling.Equator.Loop.Time.Light.Slab

variable {k n : ℕ} {d a u c S : ℕ+} (D : Axis k d a) (U : Axis k u c)

def core (x : Chess.Box (PairRow n S) k k) : Rect n S.val d u :=
  fun i j => readRow n S (x (D.mid i) (U.mid j))

def ends (x : Chess.Box (PairRow n S) k k) : Ends n S d u where
  x s j := readRow n S (x (D.edge s) (U.mid j))
  y s i := readRow n S (x (D.mid i) (U.edge s))

def localMark (h : Ends n S d u → ℝ) (x : Chess.Box (PairRow n S) k k) : ℂ :=
  charge h (core D U x) (ends D U x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
end
