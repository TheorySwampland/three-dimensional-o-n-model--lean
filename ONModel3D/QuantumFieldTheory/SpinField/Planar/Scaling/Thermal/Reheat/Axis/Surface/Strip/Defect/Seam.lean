module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Whole
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Connect.Face

/-! Identify the four incident seams after reflecting the physical coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Mark

open Equator.Loop.Time.Light
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Heat.Board.Space (Rect Line Label vertical horizontal endpoint)
open Strip.Board.Space (inside body cover idle join cylinder line_product)
open scoped Classical

variable (β : Length.Band)

open Planar.Recovery.Plane.Pressure.Thermal.Pillow (alternate four fourSize FourIndex)
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile
open Planar.Recovery.Plane.Defect.Mark
  (All grid grid_x grid_y grid_hole grid_inner grid_outer outsideEnds Ends)
open Strip.Board.Space (join_comp join_comm oriented_body)

variable {N : ℕ+} {n : ℕ} {S : ℕ+} {W H : ZMod N.val → ℕ+}

def fullX (v : All W H n S) (i : Planar.Recovery.Plane.Pressure.Thermal.Pillow.Tile N) : ℝ :=
  join β (vertical (v i) true) (vertical (v (i.1+1,i.2)) false)

def fullY (v : All W H n S) (i : Planar.Recovery.Plane.Pressure.Thermal.Pillow.Tile N) : ℝ :=
  join β (horizontal (v i) true) (horizontal (v (i.1,i.2+1)) false)

variable (d a u c : ℕ+)

local notation "W" => alternate d a
local notation "H" => alternate u c

private theorem arranged_x (v : All W H n S) (r t s : Bool) :
    let g := grid d a u c n S v
    join β (vertical (g.1 r t) s) ((outsideEnds (S:=S) g.2 r t).x s) =
      join β (vertical (v (even t,even r)) (Bool.xor t s))
        (vertical (v (odd (!s),even r)) (Bool.xor (!s) t)) := by
  dsimp only
  refine Eq.trans ?_ (join_comp β (turn r u c)
    (vertical (v (even t,even r)) (Bool.xor t s))
    (vertical (v (odd (!s),even r)) (Bool.xor (!s) t)))
  apply congrArg₂ (fun (x y : Line n S.val u) => join β x y)
  · funext j
    change (grid d a u c n S v).1 r t (endpoint d s) j = _
    rw [grid_hole, (turn_oriented d a t).endpoint]
    rfl
  · funext j
    rw [grid_x, (turnOdd_oriented d a (!s)).endpoint]
    rfl

private theorem arranged_y (v : All W H n S) (r t s : Bool) :
    let g := grid d a u c n S v
    join β (horizontal (g.1 r t) s) ((outsideEnds (S:=S) g.2 r t).y s) =
      join β (horizontal (v (even t,even r)) (Bool.xor r s))
        (horizontal (v (even t,odd (!s))) (Bool.xor (!s) r)) := by
  dsimp only
  refine Eq.trans ?_ (join_comp β (turn t d a)
    (horizontal (v (even t,even r)) (Bool.xor r s))
    (horizontal (v (even t,odd (!s))) (Bool.xor (!s) r)))
  apply congrArg₂ (fun (x y : Line n S.val d) => join β x y)
  · funext i
    change (grid d a u c n S v).1 r t i (endpoint u s) = _
    rw [grid_hole, (turn_oriented u c r).endpoint]
    rfl
  · funext i
    rw [grid_y, (turnOdd_oriented u c (!s)).endpoint]
    rfl

theorem hole_x (v : All W H n S) (r t : Bool) :
    let g := grid d a u c n S v
    fullX β v (hole r t).val =
      join β (vertical (g.1 r t) (!t)) ((outsideEnds (S:=S) g.2 r t).x (!t)) := by
  change join β (vertical (v (even t,even r)) true) (vertical (v (even t+1,even r)) false) = _
  rw [even_next]
  have h := (arranged_x β d a u c v r t (!t)).symm
  cases t <;> exact h

theorem band_x (v : All W H n S) (r z : Bool) :
    let g := grid d a u c n S v
    fullX β v (band r z).val =
      join β (vertical (g.1 r (!z)) (!z)) ((outsideEnds (S:=S) g.2 r (!z)).x (!z)) := by
  change join β (vertical (v (odd z,even r)) true) (vertical (v (odd z+1,even r)) false) = _
  rw [odd_next, join_comm]
  have h := (arranged_x β d a u c v r (!z) (!z)).symm
  cases z <;> exact h

theorem hole_y (v : All W H n S) (r t : Bool) :
    let g := grid d a u c n S v
    fullY β v (hole r t).val =
      join β (horizontal (g.1 r t) (!r)) ((outsideEnds (S:=S) g.2 r t).y (!r)) := by
  change join β (horizontal (v (even t,even r)) true) (horizontal (v (even t,even r+1)) false) = _
  rw [even_next]
  have h := (arranged_y β d a u c v r t (!r)).symm
  cases r <;> exact h

theorem gap_y (v : All W H n S) (s t : Bool) :
    let g := grid d a u c n S v
    fullY β v (gap s t).val =
      join β (horizontal (g.1 (!s) t) (!s)) ((outsideEnds (S:=S) g.2 (!s) t).y (!s)) := by
  change join β (horizontal (v (even t,odd s)) true) (horizontal (v (even t,odd s+1)) false) = _
  rw [odd_next, join_comm]
  have h := (arranged_y β d a u c v (!s) t (!s)).symm
  cases s <;> exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Mark
end
