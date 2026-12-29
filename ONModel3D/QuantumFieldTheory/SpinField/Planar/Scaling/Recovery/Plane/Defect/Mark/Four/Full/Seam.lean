module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Whole
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Connect.Face

/-! Identify the four physical seams at each deleted rectangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Balance.Heat.Board Balance.Heat.Board.Space Balance.Heat.Board.Pillow.Tile
open Pressure.Thermal.Pillow (alternate four FourIndex)

variable {N : ℕ+} {n : ℕ} {S : ℕ+} {W H : ZMod N.val → ℕ+}

def fullX (v : All W H n S) (i : Pressure.Thermal.Pillow.Tile N) : ℝ :=
  join (vertical (v i) true) (vertical (v (i.1+1,i.2)) false)

def fullY (v : All W H n S) (i : Pressure.Thermal.Pillow.Tile N) : ℝ :=
  join (horizontal (v i) true) (horizontal (v (i.1,i.2+1)) false)

variable (d a u c : ℕ+)

local notation "W" => alternate d a
local notation "H" => alternate u c

private theorem arranged_x (v : All W H n S) (r t s : Bool) :
    let g := grid d a u c n S v
    join (vertical (g.1 r t) s) ((outsideEnds (S:=S) g.2 r t).x s) =
      join (vertical (v (even t,even r)) (Bool.xor t s))
        (vertical (v (odd (!s),even r)) (Bool.xor (!s) t)) := by
  dsimp only
  refine Eq.trans ?_ (join_comp (turn r u c)
    (vertical (v (even t,even r)) (Bool.xor t s))
    (vertical (v (odd (!s),even r)) (Bool.xor (!s) t)))
  apply congrArg₂ (fun (x y : Line n S.val u) => join x y)
  · funext j
    change (grid d a u c n S v).1 r t (endpoint d s) j = _
    rw [grid_hole, (turn_oriented d a t).endpoint]
    rfl
  · funext j
    rw [grid_x, (turnOdd_oriented d a (!s)).endpoint]
    rfl

private theorem arranged_y (v : All W H n S) (r t s : Bool) :
    let g := grid d a u c n S v
    join (horizontal (g.1 r t) s) ((outsideEnds (S:=S) g.2 r t).y s) =
      join (horizontal (v (even t,even r)) (Bool.xor r s))
        (horizontal (v (even t,odd (!s))) (Bool.xor (!s) r)) := by
  dsimp only
  refine Eq.trans ?_ (join_comp (turn t d a)
    (horizontal (v (even t,even r)) (Bool.xor r s))
    (horizontal (v (even t,odd (!s))) (Bool.xor (!s) r)))
  apply congrArg₂ (fun (x y : Line n S.val d) => join x y)
  · funext i
    change (grid d a u c n S v).1 r t i (endpoint u s) = _
    rw [grid_hole, (turn_oriented u c r).endpoint]
    rfl
  · funext i
    rw [grid_y, (turnOdd_oriented u c (!s)).endpoint]
    rfl

theorem hole_x (v : All W H n S) (r t : Bool) :
    let g := grid d a u c n S v
    fullX v (hole r t).val =
      join (vertical (g.1 r t) (!t)) ((outsideEnds (S:=S) g.2 r t).x (!t)) := by
  change join (vertical (v (even t,even r)) true) (vertical (v (even t+1,even r)) false) = _
  rw [even_next]
  have h := (arranged_x d a u c v r t (!t)).symm
  cases t <;> exact h

theorem band_x (v : All W H n S) (r z : Bool) :
    let g := grid d a u c n S v
    fullX v (band r z).val =
      join (vertical (g.1 r (!z)) (!z)) ((outsideEnds (S:=S) g.2 r (!z)).x (!z)) := by
  change join (vertical (v (odd z,even r)) true) (vertical (v (odd z+1,even r)) false) = _
  rw [odd_next, join_comm]
  have h := (arranged_x d a u c v r (!z) (!z)).symm
  cases z <;> exact h

theorem hole_y (v : All W H n S) (r t : Bool) :
    let g := grid d a u c n S v
    fullY v (hole r t).val =
      join (horizontal (g.1 r t) (!r)) ((outsideEnds (S:=S) g.2 r t).y (!r)) := by
  change join (horizontal (v (even t,even r)) true) (horizontal (v (even t,even r+1)) false) = _
  rw [even_next]
  have h := (arranged_y d a u c v r t (!r)).symm
  cases r <;> exact h

theorem gap_y (v : All W H n S) (s t : Bool) :
    let g := grid d a u c n S v
    fullY v (gap s t).val =
      join (horizontal (g.1 (!s) t) (!s)) ((outsideEnds (S:=S) g.2 (!s) t).y (!s)) := by
  change join (horizontal (v (even t,odd s)) true) (horizontal (v (even t,odd s+1)) false) = _
  rw [odd_next, join_comm]
  have h := (arranged_y d a u c v (!s) t (!s)).symm
  cases s <;> exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
end
