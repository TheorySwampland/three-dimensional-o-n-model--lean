module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Whole.Coordinate
import Mathlib.Logic.Equiv.Prod

/-! Split the full spin array into the deleted rectangles and their
complement. On the four-cell board each tile is read in the physical
coordinates of its own reflected cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Balance.Heat.Board Balance.Heat.Board.Space
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Classical
open Balance.Heat.Board.Pillow (Pieces)
open Balance.Heat.Board.Pillow.Tile
open Pressure.Thermal.Pillow (alternate four)

def separate {N : ℕ+} (W H : ZMod N.val → ℕ+) (k : Finset (Pressure.Thermal.Pillow.Tile N))
    (n : ℕ) (S : ℕ+) :
    All W H n S ≃ Pieces W H k n S.val × Pieces W H (kᶜ) n S.val := by
  let R (i : Pressure.Thermal.Pillow.Tile N) := Rect n S.val (W i.1) (H i.2)
  let e : {i // i ∉ k} ≃ ↥(kᶜ) := Equiv.subtypeEquivRight fun _ => Finset.mem_compl.symm
  exact (Equiv.piEquivPiSubtypeProd (· ∈ k) R).trans
    ((Equiv.refl _).prodCongr (Equiv.piCongrLeft' (fun i => R i.val) e))

variable {n : ℕ} {S d a u c : ℕ+}

variable (d a u c)
local notation "W" => alternate d a
local notation "H" => alternate u c

def grid (n : ℕ) (S : ℕ+) :
    All W H n S ≃ Grid n S.val d u × Outer n S.val d a u c :=
  (separate W H four n S).trans
    ((arrangeInner d a u c n S.val).prodCongr (arrangeOuter d a u c n S.val))

theorem grid_inner (v : All W H n S) :
    (grid d a u c n S v).1 = arrangeInner d a u c n S.val (fun i => v i.val) := rfl

theorem grid_outer (v : All W H n S) :
    (grid d a u c n S v).2 = arrangeOuter d a u c n S.val (fun i => v i.val) := rfl

theorem grid_hole (v : All W H n S) (r t : Bool) (i : Fin d.val) (j : Fin u.val) :
    (grid d a u c n S v).1 r t i j = v (even t,even r) (turn t d a i) (turn r u c j) :=
  arrange_hole d a u c (fun k => v k.val) r t i j

theorem grid_x (v : All W H n S) (r t s : Bool) (j : Fin u.val) :
    (outsideEnds (S := S) (grid d a u c n S v).2 r t).x s j =
      v (odd (!s),even r) (turnOdd (!s) d a (endpoint a t)) (turn r u c j) :=
  arrange_band d a u c (fun k => v k.val) r (!s) _ _

theorem grid_y (v : All W H n S) (r t s : Bool) (i : Fin d.val) :
    (outsideEnds (S := S) (grid d a u c n S v).2 r t).y s i =
      v (even t,odd (!s)) (turn t d a i) (turnOdd (!s) u c (endpoint c r)) :=
  arrange_gap d a u c (fun k => v k.val) (!s) t _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
end
