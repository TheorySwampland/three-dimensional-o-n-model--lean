module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Base
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Base
import Mathlib.Tactic.Ring

/-! The thermal charge cancels precisely one rectangle and its four incident seams. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Mark

open Equator.Loop.Time.Light
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Heat.Board.Space (Rect Line Label vertical horizontal endpoint)
open Strip.Board.Space (inside body cover idle join cylinder line_product)
open scoped Classical

variable (β : Length.Band)

open Planar.Recovery.Plane.Defect.Mark (Ends outsideEnds x_product y_product)
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile (Outer Grid Marks)
open Strip.Board.Pillow.Tile (belt exterior opening)

set_option synthInstance.maxSize 2048

variable {n : ℕ} {S d a u c : ℕ+}

def removed (A : Rect n S.val d u) (e : Ends n S d u) : ℝ :=
  body β A * (∏ s, join β (vertical A s) (e.x s)) *
    (∏ s, join β (horizontal A s) (e.y s))

def fill (p : Bool → Label n S.val d) (e : Ends n S d u) : ℝ :=
  (∏ s, idle β (e.x s)) * (∏ s, cover β (p s) (e.y s))

def charge (h : Ends n S d u → ℝ) (A : Rect n S.val d u) (e : Ends n S d u) : ℝ :=
  (Fintype.card (Rect n S.val d u) : ℝ)⁻¹ * h e / removed β A e

private theorem bond_pos (x y : Slab.Angular.Bits n) : 0 < Strip.Board.Double.bond β n x y :=
  Real.exp_pos _

private theorem across_pos {m : ℕ} (x y : Double.Column n m) : 0 < Strip.Board.Double.across β x y :=
  Finset.prod_pos fun _ _ => mul_pos (bond_pos β ..) (bond_pos β ..)

private theorem site_pos (x : Double.Column n S.val) : 0 < Strip.Board.Double.siteWeight β x := by
  have hc : 0 < (Fintype.card (Slab.Angular.Bits n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact Finset.prod_pos fun _ _ =>
    mul_pos (pow_pos (inv_pos.mpr hc) 2) (mul_pos (bond_pos β ..) (bond_pos β ..))

private theorem inside_pos {w : ℕ+} (x : Line n S.val w) : 0 < inside β x :=
  Finset.prod_pos fun _ _ => across_pos β _ _

private theorem join_pos {w : ℕ+} (x y : Line n S.val w) : 0 < join β x y :=
  Finset.prod_pos fun _ _ => across_pos β _ _

theorem removed_pos (A : Rect n S.val d u) (e : Ends n S d u) : 0 < removed β A e := by
  have hb : 0 < body β A :=
    mul_pos (mul_pos (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => site_pos β (A i j))
      (Finset.prod_pos fun j _ => inside_pos β (w := d) (fun i => A i j)))
        (Finset.prod_pos fun i _ => inside_pos β (A i))
  exact mul_pos (mul_pos hb (Finset.prod_pos fun s _ => join_pos β (vertical A s) (e.x s)))
    (Finset.prod_pos fun s _ => join_pos β (horizontal A s) (e.y s))

theorem delete (h : Ends n S d u → ℝ) (A : Rect n S.val d u) (e : Ends n S d u) :
    removed β A e * charge β h A e = (Fintype.card (Rect n S.val d u) : ℝ)⁻¹ * h e :=
  mul_div_cancel₀ _ (removed_pos β A e).ne'

theorem integrate (h : Ends n S d u → ℝ) (e : Ends n S d u) :
    (∑ A : Rect n S.val d u, removed β A e * charge β h A e) = h e := by
  have hc : 0 < (Fintype.card (Rect n S.val d u) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [delete,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ hc.ne',one_mul]

def base (U : Outer n S.val d a u c) : ℝ :=
  (∏ r, ∏ z, body β (U.1 r z)) * (∏ s, belt β (U.2.1 s) (U.2.2 s)) *
    (∏ r, ∏ s, ∏ z, join β (horizontal (U.1 r z) (!s)) (horizontal (U.2.2 s z) r))

theorem fill_four (q : Marks n S.val d) (U : Outer n S.val d a u c) :
    base β U * (∏ r, ∏ t, fill β (fun s => q (!s) r t) (outsideEnds U r t)) = exterior β q U := by
  have hx := x_product (fun r z t => idle β (vertical (U.1 r z) t))
  have hy := y_product (fun s r t => cover β (q s r t) (horizontal (U.2.1 s t) r))
  simp only [fill,outsideEnds,Finset.prod_mul_distrib]
  rw [hx,hy]
  simp only [base,exterior,opening,cylinder,Finset.prod_mul_distrib]
  ring

def supplied (h : Ends n S d u → ℝ) (U : Outer n S.val d a u c) : ℝ :=
  base β U * ∏ r, ∏ t, h (outsideEnds U r t)

theorem integrate_four (h : Ends n S d u → ℝ) (U : Outer n S.val d a u c) :
    (∑ A : Grid n S.val d u,
      (base β U * (∏ r, ∏ t, removed β (A r t) (outsideEnds U r t))) *
        ∏ r, ∏ t, charge β h (A r t) (outsideEnds U r t)) =
      supplied β h U := by
  simp only [supplied,← integrate β h,Finset.mul_sum,Fintype.prod_sum,Finset.prod_mul_distrib,
    mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Mark
end
