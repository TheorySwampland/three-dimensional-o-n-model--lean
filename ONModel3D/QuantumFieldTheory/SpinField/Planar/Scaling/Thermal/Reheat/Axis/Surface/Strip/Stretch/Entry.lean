module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch.Single.Entry
import Mathlib.Tactic.Ring

/-! An open thermal aperture reads exactly the two marked ends of its rectangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Stretch.Single

open Planar.Recovery.Plane
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow
  (Active innerLabels outerLabels surface)
open Planar.Recovery.Plane.Pressure.Thermal.Pillow (alternate four)
open Planar.Recovery.Plane.Balance.Optimize (D E F G copies twice)
open _root_.Matrix
open scoped Classical Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

variable (β : Length.Band)

open Planar.Recovery.Plane.Defect.Cell (tiles board faces)
open Planar.Recovery.Plane.Balance.Heat.Board.Space (Rect pairing retain horizontal)
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow (Pieces pieces)
open Planar.Recovery.Plane.Pressure.Thermal.Stretch.Single (onlyTile onlyOne marks rim_mark)
open Strip.Board.Space (cylinder cover strip_cover)
open Strip.Board.Pillow (xFace yFace columns_eq)

attribute [local instance] onlyOne

variable (d a b c : ℕ+) (L g n : ℕ)

local notation "W" => Defect.Cell.split d a
local notation "H" => Defect.Cell.split b c
local notation "A" => tiles false
local notation "S" => board d a b c false
local notation "I" => Active d L n

def matrix :=
  let e := faces d a b c false L n
  (Time.active (Strip.Board.Double.layer β S n) L g).submatrix (e.prodCongr e) (e.prodCongr e)

private theorem only_weight (u v : E I) [NeZero (2*L+2*g)]
    (p : Pieces W H A n (2*L+2*g)) :
    let e := faces d a b c false L n
    let z := p onlyTile
    Strip.Board.Pillow.weight β W H A (Time.loop L g (fun j => (e u.1 j,e v.1 j)) (fun j => (e u.2 j,e v.2 j)))
      p onlyTile = cylinder β z * cover β (marks d L g n u v false) (horizontal z false) *
        cover β (marks d L g n u v true) (horizontal z true) := by
  have h₁ : (onlyTile.val.1+1,onlyTile.val.2) ∉ A := by decide
  have h₂ : (onlyTile.val.1 + -1,onlyTile.val.2) ∉ A := by decide
  have h₃ : (onlyTile.val.1,onlyTile.val.2+1) ∉ A := by decide
  have h₄ : (onlyTile.val.1,onlyTile.val.2 + -1) ∉ A := by decide
  intro e z
  rw [Strip.Board.Pillow.weight,xFace,dite_eq_right h₁,ite_eq_right h₂,yFace,dite_eq_right h₃,
    ite_eq_right h₄,rim_mark d a b c L g n u v true,rim_mark d a b c L g n u v false]
  unfold cylinder
  dsimp only [z]
  have h (w r s x y : ℝ) : w * (r*s) * (x*y) = w*s*r*y*x := by ring
  exact h _ _ _ _ _

theorem entry [NeZero (2*L+2*g)] (u v : E I) :
    matrix β d a b c L g n u v =
      pairing (Strip.Board.Space.strip β n (Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.duration L g) d ^ b.val)
        (retain (marks d L g n u v false)) (retain (marks d L g n u v true)) := by
  let e := faces d a b c false L n
  let f : ((S).Site → Double.Column n (2*L+2*g)) ≃ Rect n (2*L+2*g) d b :=
    (pieces W H A).trans (Equiv.piUnique _)
  refine (Strip.Board.Pillow.Tile.relabelled β S L g e u v).trans ?_
  refine Eq.trans ?_ (strip_cover β n (Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.duration L g) d b
    (marks d L g n u v false) (marks d L g n u v true)).symm
  refine Fintype.sum_equiv f _ _ fun x => ?_
  rw [columns_eq β W H A,Fintype.prod_unique]
  exact only_weight β d a b c L g n u v (pieces W H A x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Stretch.Single
end
