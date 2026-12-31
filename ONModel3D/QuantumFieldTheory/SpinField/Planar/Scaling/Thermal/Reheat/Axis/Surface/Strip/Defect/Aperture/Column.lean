module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Aperture.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Light.Duality.Column

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Light.Duality.Column
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Atlas

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch.Single.Entry
import Mathlib.Tactic.Ring

/-! Collect the physical cycle into singly marked thermal columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect

open Matrix
open Equator.Loop.Time.Light.Slab
open Equator.Loop.Time.Lower.Duality
open Planar.Recovery.Plane.Balance.Heat.Board
open scoped Classical Kronecker Matrix.Norms.L2Operator

variable (β : Length.Band)

set_option synthInstance.maxSize 1024


open Planar.Recovery.Plane.Balance.Heat.Board.Pillow
open Planar.Recovery.Plane.Balance.Heat.Board.Space (horizontal Rect)
open Planar.Recovery.Plane.Pressure.Thermal.Stretch.Single (onlyTile)
open Planar.Recovery.Plane.Defect.Cell (board split tiles faces)
open Equator.Loop.Time.Lower.Duality.Side (pulse)

namespace Column

open Equator.Loop.Time.Lower.Duality.Column (marks columns pair rim_marks pieces_columns)

local instance onlyOne : Unique ↥(tiles false) where
  default := ⟨(0,0), by decide⟩
  uniq := by decide

variable (d a u c : ℕ+) (n : ℕ) {m : ℕ}

local notation "W" => split d a
local notation "H" => split u c
local notation "K" => tiles false
local notation "D" => board d a u c false

private theorem only_weight [NeZero m] (p : Fin m → (D).Signs n 1) (v : Pieces W H K n m) :
    Strip.Board.Pillow.weight β W H K p v onlyTile =
      Strip.Board.Space.cylinder β (v onlyTile) * Strip.Board.Space.cover β (marks d a u c n p false) (horizontal (v onlyTile) false) *
        Strip.Board.Space.cover β (marks d a u c n p true) (horizontal (v onlyTile) true) := by
  have h₁ : (onlyTile.val.1+1,onlyTile.val.2) ∉ K := by decide
  have h₂ : (onlyTile.val.1 + -1,onlyTile.val.2) ∉ K := by decide
  have h₃ : (onlyTile.val.1,onlyTile.val.2+1) ∉ K := by decide
  have h₄ : (onlyTile.val.1,onlyTile.val.2 + -1) ∉ K := by decide
  rw [Strip.Board.Pillow.weight, Strip.Board.Pillow.xFace, dite_eq_right h₁, ite_eq_right h₂, Strip.Board.Pillow.yFace, dite_eq_right h₃,
    ite_eq_right h₄, rim_marks d a u c n p true, rim_marks d a u c n p false]
  unfold Strip.Board.Space.cylinder
  have h (w r s x y : ℝ) : w * (r*s) * (x*y) = w*s*r*y*x := by ring
  exact h _ _ _ _ _

private theorem cycle_eq [NeZero m] (p : Fin m → (D).Signs n 1) (X : (D).Site → Double.Column n m) :
    let R := columns d a u c n X
    Strip.Board.Double.cycle β (D) n p ((D).arrange n m X) =
      Strip.Board.Space.cylinder β R * Strip.Board.Space.cover β (marks d a u c n p false) (horizontal R false) *
        Strip.Board.Space.cover β (marks d a u c n p true) (horizontal R true) := by
  dsimp only
  rw [Strip.Board.Double.cycle_columns, Strip.Board.Pillow.columns_eq, Fintype.prod_unique]
  change Strip.Board.Pillow.weight β W H K p (pieces W H K X) onlyTile = _
  rw [only_weight, pieces_columns]
  rfl

/-- Group an arbitrarily marked doubled cycle into columns, carrying an
arbitrary factor of the original sheet tables through the change of variables. -/
theorem sum [NeZero m] (p : Fin m → (D).Signs n 1) (F : (Fin m → (D).Tables n) → ℂ) :
    (∑ U, (Strip.Board.Double.cycle β (D) n p U : ℂ) * F U) =
      ∑ R : Rect n m d u, ((Strip.Board.Space.cylinder β R * Strip.Board.Space.cover β (marks d a u c n p false) (horizontal R false) *
        Strip.Board.Space.cover β (marks d a u c n p true) (horizontal R true) : ℝ) : ℂ) * F (pair d a u c n R) := by
  let e := ((D).arrange n m).symm.trans (columns d a u c n (m := m))
  refine Fintype.sum_equiv e _ _ fun U => ?_
  let X := ((D).arrange n m).symm U
  have hU : (D).arrange n m X = U := ((D).arrange n m).apply_symm_apply U
  have hF : pair d a u c n (e U) = U := by
    change (D).arrange n m ((columns d a u c n).symm (columns d a u c n X)) = U
    rw [Equiv.symm_apply_apply, hU]
  have h := (congrArg (Strip.Board.Double.cycle β (D) n p) hU).symm.trans (cycle_eq β d a u c n p X)
  exact congrArg₂ (· * ·) (congrArg Complex.ofReal h) (congrArg F hF.symm)

end Column

open Equator.Loop.Time.Lower.Duality.Thread (Four price label marks pattern)

theorem rect_sum (d a u c : ℕ+) (b k n : ℕ)
    (w : Matrix (Active d b n) (Active d b n) ℝ)
    (read : (board d a u c false).SpinTable n → (board d a u c false).SpinTable n → ℂ)
    {L m : ℕ} [NeZero m] (hl : k+b+k+1 = 2*L)
    (h : m = k+b+k+1+(k+b+k+1)+(k+b+k+1+(k+b+k+1)))
    {j r s t : ℤ} (hj : j.natAbs < L) (hr : r.natAbs < L) (hs : s.natAbs < L) (ht : t.natAbs < L) :
    Defect.Side.blockTrace β (board d a u c false) n b k (faces d a u c false b n) w read L j r s t =
      ∑ x : Four (Active d b n × Active d b n), ∑ y : Four (Active d b n × Active d b n),
        ((price w x * price w y : ℝ) : ℂ) *
          ∑ U : Space.Rect n m d u, ((Strip.Board.Space.cylinder β U *
            Strip.Board.Space.cover β (label d b k n h x) (Space.horizontal U false) *
            Strip.Board.Space.cover β (label d b k n h y) (Space.horizontal U true) : ℝ) : ℂ) *
            ∏ i : Fin m, pulse (board d a u c false) n read L j r s t i.val
              (Equator.Loop.Time.Lower.Duality.Column.pair d a u c n U i) (Equator.Loop.Time.Lower.Duality.Column.pair d a u c n U (i+1)) := by
  rw [Defect.Side.blockTrace_paths β (board d a u c false) n b k (faces d a u c false b n)
    w read hl h hj hr hs ht]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg (_ * ·) ?_
  rw [Defect.Column.sum β d a u c n (pattern k (faces d a u c false b n) h x y)
    (fun U => ∏ i : Fin m, pulse (board d a u c false) n read L j r s t i.val
      (U i) (U (i+1)))]
  rw [marks d a u c b k n h x y false, marks d a u c b k n h x y true]
  simp only [Bool.false_eq_true, ite_false, ite_true]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect
end
