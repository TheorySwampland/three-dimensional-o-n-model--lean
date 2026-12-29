module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Light.Duality.Column.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Atlas
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch.Single.Entry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Mark
import Mathlib.Tactic.Ring

/-! # Sum a singly punctured doubled cycle as a rectangular cylinder -/

public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Column

open Recovery.Plane
open Balance.Heat.Board (Double)
open Balance.Heat.Board.Pillow
open Balance.Heat.Board.Space (cylinder cover horizontal Label Rect)
open Pressure.Thermal.Stretch.Single (onlyTile address chosen_face)
open Defect.Cell (board ports split tiles)
open scoped Classical

set_option synthInstance.maxSize 1024

local instance onlyOne : Unique ↥(tiles false) where
  default := ⟨(0,0), by decide⟩
  uniq := by decide

variable (d a u c : ℕ+) (n : ℕ) {m : ℕ}

local notation "W" => split d a
local notation "H" => split u c
local notation "K" => tiles false
local notation "D" => board d a u c false

private theorem rim_marks (p : Fin m → (D).Signs n 1) (s : Bool) :
    rim W H K p onlyTile s = marks d a u c n p s := by
  funext i k
  exact congrFun (Tile.tag_chosen W H K 1 p (!s) (address d a u c s i)
    (ports d a u c false (s,i)) (chosen_face d a u c s i)) k

private theorem only_weight [NeZero m] (p : Fin m → (D).Signs n 1) (v : Pieces W H K n m) :
    Balance.Heat.Board.Pillow.weight W H K p v onlyTile =
      cylinder (v onlyTile) * cover (marks d a u c n p false) (horizontal (v onlyTile) false) *
        cover (marks d a u c n p true) (horizontal (v onlyTile) true) := by
  have h₁ : (onlyTile.val.1+1,onlyTile.val.2) ∉ K := by decide
  have h₂ : (onlyTile.val.1 + -1,onlyTile.val.2) ∉ K := by decide
  have h₃ : (onlyTile.val.1,onlyTile.val.2+1) ∉ K := by decide
  have h₄ : (onlyTile.val.1,onlyTile.val.2 + -1) ∉ K := by decide
  rw [Balance.Heat.Board.Pillow.weight, xFace, dite_eq_right h₁, ite_eq_right h₂, yFace, dite_eq_right h₃,
    ite_eq_right h₄, rim_marks d a u c n p true, rim_marks d a u c n p false]
  unfold cylinder
  have h (w r s x y : ℝ) : w * (r*s) * (x*y) = w*s*r*y*x := by ring
  exact h _ _ _ _ _

private theorem pieces_columns (X : (D).Site → Double.Column n m) :
    pieces W H K X onlyTile = columns d a u c n X := by
  funext i j
  rfl

private theorem cycle_eq [NeZero m] (p : Fin m → (D).Signs n 1) (X : (D).Site → Double.Column n m) :
    let R := columns d a u c n X
    (D).cycle n p ((D).arrange n m X) =
      cylinder R * cover (marks d a u c n p false) (horizontal R false) *
        cover (marks d a u c n p true) (horizontal R true) := by
  dsimp only
  rw [Double.cycle_columns, columns_eq, Fintype.prod_unique]
  change Balance.Heat.Board.Pillow.weight W H K p (pieces W H K X) onlyTile = _
  rw [only_weight, pieces_columns]
  rfl

/-- Group an arbitrarily marked doubled cycle into columns, carrying an
arbitrary factor of the original sheet tables through the change of variables. -/
theorem sum [NeZero m] (p : Fin m → (D).Signs n 1) (F : (Fin m → (D).Tables n) → ℂ) :
    (∑ U, ((D).cycle n p U : ℂ) * F U) =
      ∑ R : Rect n m d u, ((cylinder R * cover (marks d a u c n p false) (horizontal R false) *
        cover (marks d a u c n p true) (horizontal R true) : ℝ) : ℂ) * F (pair d a u c n R) := by
  let e := ((D).arrange n m).symm.trans (columns d a u c n (m := m))
  refine Fintype.sum_equiv e _ _ fun U => ?_
  let X := ((D).arrange n m).symm U
  have hU : (D).arrange n m X = U := ((D).arrange n m).apply_symm_apply U
  have hF : pair d a u c n (e U) = U := by
    change (D).arrange n m ((columns d a u c n).symm (columns d a u c n X)) = U
    rw [Equiv.symm_apply_apply, hU]
  have h := (congrArg ((D).cycle n p) hU).symm.trans (cycle_eq d a u c n p X)
  exact congrArg₂ (· * ·) (congrArg Complex.ofReal h) (congrArg F hF.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Column
end
