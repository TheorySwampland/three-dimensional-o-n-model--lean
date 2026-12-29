module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Atlas
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Strip.Path

/-! # Face labels and column coordinates of the single aperture -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Column

open Recovery.Plane
open Balance.Heat.Board (Double)
open Balance.Heat.Board.Space (Label Rect)
open Defect.Cell (board ports)

variable (d a u c : ℕ+) (n : ℕ) {m : ℕ}

/-- Read either of the two aperture faces on every time slice. -/
def marks (p : Fin m → (board d a u c false).Signs n 1) (s : Bool) : Label n m d :=
  fun i k => (p k).map fun q =>
    (q.1 (ports d a u c false (s,i)), q.2 (ports d a u c false (s,i)))

/-- Columns in the width and height coordinates of the inner atlas. -/
def columns : ((board d a u c false).Site → Double.Column n m) ≃ Rect n m d u where
  toFun X i j := X (Atlas.inside d a u c (i,j))
  invFun R x :=
    let ij := (Atlas.inside d a u c).symm x
    R ij.1 ij.2
  left_inv X := by
    funext x
    exact congrArg X ((Atlas.inside d a u c).apply_symm_apply x)
  right_inv R := by
    funext i j
    exact congrArg (fun ij : Fin d.val × Fin u.val => R ij.1 ij.2)
      ((Atlas.inside d a u c).symm_apply_apply (i,j))

/-- Reassemble the two sheet tables at each time from their rectangular columns. -/
def pair (R : Rect n m d u) : Fin m → (board d a u c false).Tables n :=
  (board d a u c false).arrange n m ((columns d a u c n).symm R)

theorem pair_left (R : Rect n m d u) (t : Fin m) (i : Fin d.val) (j : Fin u.val) :
    (pair d a u c n R t).1 (Atlas.inside d a u c (i,j)) = (R i j t).1 := by
  change (R ((Atlas.inside d a u c).symm (Atlas.inside d a u c (i,j))).1
    ((Atlas.inside d a u c).symm (Atlas.inside d a u c (i,j))).2 t).1 = _
  rw [Equiv.symm_apply_apply]

theorem pair_right (R : Rect n m d u) (t : Fin m) (i : Fin d.val) (j : Fin u.val) :
    (pair d a u c n R t).2 (Atlas.inside d a u c (i,j)) = (R i j t).2 := by
  change (R ((Atlas.inside d a u c).symm (Atlas.inside d a u c (i,j))).1
    ((Atlas.inside d a u c).symm (Atlas.inside d a u c (i,j))).2 t).2 = _
  rw [Equiv.symm_apply_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Column
end
