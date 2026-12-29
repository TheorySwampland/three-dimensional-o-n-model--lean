module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Box.Definition

/-! The single mark on the large torus reads the distinguished tile
and the adjacent boundary lines of its two neighboring tiles. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Pressure.Thermal
open Balance.Heat.Board.Space
open Scaling.Equator.Loop.Time.Light.Slab

variable {k n : ℕ} {d a u c S : ℕ+} (D : Axis k d a) (U : Axis k u c)

theorem large_mark {m : ℕ} [NeZero m] {A C : ℕ+}
    (hx : d.val+A.val = m*(k+1)) (hy : u.val+C.val = m*(k+1))
    (h : Ends n S d u → ℝ) (f : Chess.Field (PairRow n S) (m*(k+1)) (m*(k+1))) :
    let v := whole n S (Cell.split d A) (Cell.split u C) (D.single_length hx) (U.single_length hy)
      (D.pad.val : ZMod (m*(k+1))) (U.pad.val : ZMod (m*(k+1))) f
    Chess.read (Chess.origin m m (localMark D U h)) f =
      Complex.ofReal (charge h (v (0,0))
        ⟨fun s j => v (1,0) (endpoint A (!s)) j, fun s i => v (0,1) i (endpoint C (!s))⟩) := by
  let W := Cell.split d A
  let H := Cell.split u C
  let v := whole n S W H (D.single_length hx) (U.single_length hy)
    (D.pad.val : ZMod (m*(k+1))) (U.pad.val : ZMod (m*(k+1))) f
  let b := Chess.view f (0 : ZMod m) (0 : ZMod m)
  have hread (w : Pillow.Tile Cell.size) (i : Fin (W w.1).val) (j : Fin (H w.2).val)
      (p q : Fin (k+1))
      (hp : Chess.cell m (k+1) (0,p) =
        (D.pad.val : ZMod (m*(k+1))) + (Joint.offset W w.1.val : ZMod (m*(k+1))) + i.val)
      (hq : Chess.cell m (k+1) (0,q) =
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
  exact (Chess.read_origin m m (localMark D U h) f).trans
    (congrArg Complex.ofReal (congrArg₂ (charge h) hcore (congrArg₂ Ends.mk hx' hy')))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
end
