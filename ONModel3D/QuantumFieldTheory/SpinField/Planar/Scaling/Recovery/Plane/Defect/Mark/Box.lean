module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Box.Large

/-! The four reflected local marks retain their real values. In
the periodic tile coordinates they are the four defect charges. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Pressure.Thermal
open Pressure.Thermal.Pillow (alternate fourSize)
open Balance.Heat.Board.Space
open Balance.Heat.Board.Pillow.Tile (even odd turn turnOdd)
open Scaling.Equator.Loop.Time.Light.Slab

variable {k n : ℕ} {d a u c S : ℕ+} (D : Axis k d a) (U : Axis k u c)

private def signEquiv : Bool ≃ ZMod 2 := Equiv.ofBijective Axis.sign (by decide)

private theorem square_at (h : Ends n S d u → ℝ) (t r : Bool)
    (x : Chess.Box (PairRow n S) k k) :
    Chess.square (localMark D U h) (Axis.sign t) (Axis.sign r) x =
      localMark D U h (fun i j => x (Axis.orient t i) (Axis.orient r j)) := by
  cases t <;> cases r <;>
    simp [Chess.square, Chess.tile, Chess.bar, Chess.rotate, Axis.sign,
      Axis.orient, localMark, Complex.conj_ofReal,
      show (1 : ZMod 2).val = 1 by decide]

theorem small_mark (h : Ends n S d u → ℝ)
    (f : Chess.Field (PairRow n S) (2*(k+1)) (2*(k+1))) :
    let v := whole n S (alternate d a) (alternate u c) D.square_length U.square_length
      ((k+1+D.pad.val : ℕ) : ZMod (2*(k+1))) ((k+1+U.pad.val : ℕ) : ZMod (2*(k+1))) f
    let w := grid d a u c n S v
    Chess.read (Chess.square (localMark D U h)) f =
      Complex.ofReal (∏ r, ∏ t, charge h (w.1 r t) (outsideEnds (S := S) w.2 r t)) := by
  let W := alternate d a
  let H := alternate u c
  let o := ((k+1+D.pad.val : ℕ) : ZMod (2*(k+1)))
  let p := ((k+1+U.pad.val : ℕ) : ZMod (2*(k+1)))
  let v := whole n S W H D.square_length U.square_length o p f
  let w := grid d a u c n S v
  let M (t r : ZMod 2) := Chess.square (localMark D U h) t r (Chess.view f t r)
  have hcharge (r t : Bool) :
      M (signEquiv t) (signEquiv r) =
        Complex.ofReal (charge h (w.1 r t) (outsideEnds (S := S) w.2 r t)) := by
    let b : Chess.Box (PairRow n S) k k := fun i j =>
      Chess.view f (Axis.sign t) (Axis.sign r) (Axis.orient t i) (Axis.orient r j)
    have hread (z : Pillow.Tile fourSize) (i : Fin (W z.1).val) (j : Fin (H z.2).val)
        (s q : Fin (k+1))
        (hs : Chess.cell 2 (k+1) (Axis.sign t, Axis.orient t s) =
          o + (Joint.offset W z.1.val : ZMod (2*(k+1))) + i.val)
        (hq : Chess.cell 2 (k+1) (Axis.sign r, Axis.orient r q) =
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
    exact (square_at D U h t r (Chess.view f (Axis.sign t) (Axis.sign r))).trans
      (congrArg Complex.ofReal (congrArg₂ (charge h) hcore (congrArg₂ Ends.mk hx hy)))
  change Chess.read (Chess.square (localMark D U h)) f =
    Complex.ofReal (∏ r, ∏ t, charge h (w.1 r t) (outsideEnds (S := S) w.2 r t))
  calc
    _ = ∏ r : ZMod 2, ∏ t : ZMod 2, M t r := Finset.prod_comm
    _ = ∏ r : Bool, ∏ t : ZMod 2, M t (signEquiv r) :=
      (signEquiv.prod_comp (fun r => ∏ t : ZMod 2, M t r)).symm
    _ = ∏ r : Bool, ∏ t : Bool, M (signEquiv t) (signEquiv r) :=
      Finset.prod_congr rfl fun r _ => (signEquiv.prod_comp (fun t => M t (signEquiv r))).symm
    _ = _ := by
      simp only [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun t _ => hcharge r t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
end
