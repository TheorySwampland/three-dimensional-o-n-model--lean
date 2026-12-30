module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Box.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Box

/-! A single real mark gives the charges of the distinguished tile and its four reflections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Mark

open Equator.Loop.Time.Light
open Planar.Recovery.Plane.Defect
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Heat.Board.Space (Rect Line Label vertical horizontal endpoint)
open Strip.Board.Space (inside body cover idle join cylinder line_product)
open Planar.Recovery.Plane.Pressure.Thermal
open Planar.Recovery.Plane.Pressure.Thermal.Pillow renaming Tile → PTile
open scoped Classical

variable (β : Length.Band)
open Planar.Recovery.Plane.Defect.Mark
  (PairRow readRow readRow_apply All whole blockAxis whole_apply Ends)
open Planar.Recovery.Plane.Defect.Mark
  (Axis core ends grid grid_hole grid_x grid_y outsideEnds signEquiv)
open Planar.Recovery.Plane.Pressure.Thermal.Pillow (alternate fourSize)
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile (even odd turn turnOdd)

variable {k n : ℕ} {d a u c S : ℕ+} (D : Axis k d a) (U : Axis k u c)

def localMark (h : Ends n S d u → ℝ) (x : Slab.Chess.Box (PairRow n S) k k) : ℂ :=
  charge β h (core D U x) (ends D U x)

theorem large_mark {m : ℕ} [NeZero m] {A C : ℕ+}
    (hx : d.val+A.val = m*(k+1)) (hy : u.val+C.val = m*(k+1))
    (h : Ends n S d u → ℝ) (f : Slab.Chess.Field (PairRow n S) (m*(k+1)) (m*(k+1))) :
    let v := whole n S (Cell.split d A) (Cell.split u C) (D.single_length hx) (U.single_length hy)
      (D.pad.val : ZMod (m*(k+1))) (U.pad.val : ZMod (m*(k+1))) f
    Slab.Chess.read (Slab.Chess.origin m m (localMark β D U h)) f =
      Complex.ofReal (charge β h (v (0,0))
        ⟨fun s j => v (1,0) (endpoint A (!s)) j, fun s i => v (0,1) i (endpoint C (!s))⟩) := by
  let W := Cell.split d A
  let H := Cell.split u C
  let v := whole n S W H (D.single_length hx) (U.single_length hy)
    (D.pad.val : ZMod (m*(k+1))) (U.pad.val : ZMod (m*(k+1))) f
  let b := Slab.Chess.view f (0 : ZMod m) (0 : ZMod m)
  have hread (w : PTile Cell.size) (i : Fin (W w.1).val) (j : Fin (H w.2).val)
      (p q : Fin (k+1))
      (hp : Slab.Chess.cell m (k+1) (0,p) =
        (D.pad.val : ZMod (m*(k+1))) + (Joint.offset W w.1.val : ZMod (m*(k+1))) + i.val)
      (hq : Slab.Chess.cell m (k+1) (0,q) =
        (U.pad.val : ZMod (m*(k+1))) + (Joint.offset H w.2.val : ZMod (m*(k+1))) + j.val) :
      readRow n S (b p q) = v w i j :=
    (congrArg₂ (fun x y => readRow n S (f x y)) hp hq).trans
      (whole_apply n S W H (D.single_length hx) (U.single_length hy) _ _ f w i j).symm
  have hcore : core D U b = v (0,0) := by
    funext i j
    exact hread (0,0) i j (D.mid i) (U.mid j) (D.single_mid A i) (U.single_mid C j)
  have hx' : (ends D U b).x = fun s j => v (1,0) (endpoint A (!s)) j := by
    funext s j
    exact hread (1,0) (endpoint A (!s)) j (D.edge s) (U.mid j)
      (D.single_edge hx s) (U.single_mid C j)
  have hy' : (ends D U b).y = fun s i => v (0,1) i (endpoint C (!s)) := by
    funext s i
    exact hread (0,1) i (endpoint C (!s)) (D.mid i) (U.edge s)
      (D.single_mid A i) (U.single_edge hy s)
  exact (Slab.Chess.read_origin m m (localMark β D U h) f).trans
    (congrArg Complex.ofReal (congrArg₂ (charge β h) hcore (congrArg₂ Ends.mk hx' hy')))

private theorem square_at (h : Ends n S d u → ℝ) (t r : Bool)
    (x : Slab.Chess.Box (PairRow n S) k k) :
    Slab.Chess.square (localMark β D U h) (Axis.sign t) (Axis.sign r) x =
      localMark β D U h (fun i j => x (Axis.orient t i) (Axis.orient r j)) := by
  cases t <;> cases r <;>
    simp [Slab.Chess.square, Slab.Chess.tile, Slab.Chess.bar, Slab.Chess.rotate, Axis.sign,
      Axis.orient, localMark, Complex.conj_ofReal,
      show (1 : ZMod 2).val = 1 by decide]

theorem small_mark (h : Ends n S d u → ℝ)
    (f : Slab.Chess.Field (PairRow n S) (2*(k+1)) (2*(k+1))) :
    let v := whole n S (alternate d a) (alternate u c) D.square_length U.square_length
      ((k+1+D.pad.val : ℕ) : ZMod (2*(k+1))) ((k+1+U.pad.val : ℕ) : ZMod (2*(k+1))) f
    let w := grid d a u c n S v
    Slab.Chess.read (Slab.Chess.square (localMark β D U h)) f =
      Complex.ofReal (∏ r, ∏ t, charge β h (w.1 r t) (outsideEnds (S := S) w.2 r t)) := by
  let W := alternate d a
  let H := alternate u c
  let o := ((k+1+D.pad.val : ℕ) : ZMod (2*(k+1)))
  let p := ((k+1+U.pad.val : ℕ) : ZMod (2*(k+1)))
  let v := whole n S W H D.square_length U.square_length o p f
  let w := grid d a u c n S v
  let M (t r : ZMod 2) := Slab.Chess.square (localMark β D U h) t r (Slab.Chess.view f t r)
  have hcharge (r t : Bool) :
      M (signEquiv t) (signEquiv r) =
        Complex.ofReal (charge β h (w.1 r t) (outsideEnds (S := S) w.2 r t)) := by
    let b : Slab.Chess.Box (PairRow n S) k k := fun i j =>
      Slab.Chess.view f (Axis.sign t) (Axis.sign r) (Axis.orient t i) (Axis.orient r j)
    have hread (z : PTile fourSize) (i : Fin (W z.1).val) (j : Fin (H z.2).val)
        (s q : Fin (k+1))
        (hs : Slab.Chess.cell 2 (k+1) (Axis.sign t, Axis.orient t s) =
          o + (Joint.offset W z.1.val : ZMod (2*(k+1))) + i.val)
        (hq : Slab.Chess.cell 2 (k+1) (Axis.sign r, Axis.orient r q) =
          p + (Joint.offset H z.2.val : ZMod (2*(k+1))) + j.val) :
        readRow n S (b s q) = v z i j :=
      (congrArg₂ (fun x y => readRow n S (f x y)) hs hq).trans
        (whole_apply n S W H D.square_length U.square_length o p f z i j).symm
    have hcore : core D U b = w.1 r t := by
      funext i j
      exact (hread (even t, even r) (turn t d a i) (turn r u c j) (D.mid i) (U.mid j)
        (D.square_mid t i) (U.square_mid r j)).trans (grid_hole d a u c v r t i j).symm
    have hx : (ends D U b).x = (outsideEnds (S := S) w.2 r t).x := by
      funext s j
      exact (hread (odd (!s), even r) (turnOdd (!s) d a (endpoint a t)) (turn r u c j)
        (D.edge s) (U.mid j) (D.square_edge t s) (U.square_mid r j)).trans
        (grid_x d a u c v r t s j).symm
    have hy : (ends D U b).y = (outsideEnds (S := S) w.2 r t).y := by
      funext s i
      exact (hread (even t, odd (!s)) (turn t d a i) (turnOdd (!s) u c (endpoint c r))
        (D.mid i) (U.edge s) (D.square_mid t i) (U.square_edge r s)).trans
        (grid_y d a u c v r t s i).symm
    exact (square_at β D U h t r (Slab.Chess.view f (Axis.sign t) (Axis.sign r))).trans
      (congrArg Complex.ofReal (congrArg₂ (charge β h) hcore (congrArg₂ Ends.mk hx hy)))
  change Slab.Chess.read (Slab.Chess.square (localMark β D U h)) f =
    Complex.ofReal (∏ r, ∏ t, charge β h (w.1 r t) (outsideEnds (S := S) w.2 r t))
  calc
    _ = ∏ r : ZMod 2, ∏ t : ZMod 2, M t r := Finset.prod_comm
    _ = ∏ r : Bool, ∏ t : ZMod 2, M t (signEquiv r) :=
      (signEquiv.prod_comp (fun r => ∏ t : ZMod 2, M t r)).symm
    _ = ∏ r : Bool, ∏ t : Bool, M (signEquiv t) (signEquiv r) :=
      Finset.prod_congr rfl fun r _ => (signEquiv.prod_comp (fun t => M t (signEquiv r))).symm
    _ = _ := by
      simp only [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun t _ => hcharge r t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Mark
end
