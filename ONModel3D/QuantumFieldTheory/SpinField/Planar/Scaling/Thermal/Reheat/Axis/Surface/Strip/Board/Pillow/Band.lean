module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.First
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Band
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Separate
import Mathlib.Tactic.Ring

/-! Open the thermal bands and split the two inner products in reflected coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Tile

open Planar.Recovery.Plane.Balance
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow
open Planar.Recovery.Plane.Balance.Heat.Board.Space
  (Rect Line Label endpoint vertical horizontal Oriented)
open Strip.Board.Space
  (inside body cover idle join cylinder line_product oriented_body idle_comp
   cover_comp join_comp join_comm)
open scoped Classical

variable (β : Length.Band)

open Planar.Recovery.Plane.Pressure.Thermal.Pillow (alternate four FourIndex)
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile

open Planar.Recovery.Plane.Balance.Heat.Board.Space
  (Quad twins twins_pow pairing pairing_sum pairing_twins pairing_kernel
   sew_entry Strip Loop Belt retain loopEnd)
open Strip.Board.Space
  (openEdge quad_join quad_cover loopEdge loop_attach circle circle_pow)
open Optimize
open Matrix (kronecker_apply)
open scoped Kronecker

set_option synthInstance.maxSize 2048

variable {n : ℕ} {T d a b c : ℕ+}

def rowWeight (p : Bool → Bool → Label n T.val d) (x : Row n T d a c) : ℝ :=
  belt β x.1 x.2 * opening β p x.1

def bandRead (n : ℕ) (T d a c : ℕ+) (p : Bool → Bool → Label n T.val d)
    (i : Quad (Line n T.val a)) : ℝ :=
  ∑ x : Row n T d a c, rowWeight β p x *
    Space.pack (fun r z => openEdge β (bandRows x r z)) i

private theorem row_product_eq (p : Marks n T.val d) (x y : Row n T d a c) (A : Grid n T.val a b) :
    exterior β p (A,(rows n T d a c).symm (x,y)) =
      rowWeight β (p false) x * rowWeight β (p true) y *
        (∏ r, ∏ z, cylinder β (A r z) * Strip.Board.Space.join β (horizontal (A r z) true) (bandRows x r z) *
          Strip.Board.Space.join β (horizontal (A r z) false) (bandRows y r z)) := by
  let V := (rows n T d a c).symm (x,y)
  have hq : (∏ s, belt β (V.1 s) (V.2 s) * opening β (p s) (V.1 s)) =
      rowWeight β (p false) x * rowWeight β (p true) y := by
    rw [Fintype.prod_bool,mul_comm]
    rfl
  have hu (r : Bool) :
      (∏ s, ∏ z, Strip.Board.Space.join β (horizontal (A r z) (!s)) (horizontal (V.2 s z) r)) =
      (∏ z, Strip.Board.Space.join β (horizontal (A r z) true) (bandRows x r z)) *
      (∏ z, Strip.Board.Space.join β (horizontal (A r z) false) (bandRows y r z)) := by
    rw [Fintype.prod_bool,mul_comm]
    rfl
  change exterior β p (A,V) = _
  unfold exterior
  dsimp only
  rw [hq]
  simp only [hu,Finset.prod_mul_distrib]
  ring

private theorem rows_sum (p : Marks n T.val d) :
    (∑ U : Outer n T.val d a b c, exterior β p U) =
      ∑ x : Row n T d a c, ∑ y : Row n T d a c, ∑ A : Grid n T.val a b,
        exterior β p (A,(rows n T d a c).symm (x,y)) := by
  rw [Fintype.sum_prod_type,Finset.sum_comm,← (rows n T d a c).symm.sum_comp,
    Fintype.sum_prod_type]

theorem band_pairing (n : ℕ) (T d a b c : ℕ+) (p : Marks n T.val d) :
    Space.pairing (twins (twins (Strip.Board.Space.strip β n T a)) ^ b.val)
      (bandRead β n T d a c (p false)) (bandRead β n T d a c (p true)) =
      ∑ U : Outer n T.val d a b c, exterior β p U := by
  unfold bandRead
  refine (pairing_sum _ (rowWeight β (T := T) (a := a) (c := c) (p false))
    (rowWeight β (T := T) (a := a) (c := c) (p true))
    (fun x => Space.pack (fun r z => openEdge β (bandRows x r z)))
    (fun y => Space.pack (fun r z => openEdge β (bandRows y r z)))).trans ?_
  rw [rows_sum β (T := T)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [quad_join β n T a b (bandRows x) (bandRows y),Finset.mul_sum]
  exact Finset.sum_congr rfl fun A _ => (row_product_eq β (T := T) p x y A).symm

section

variable {d b : ℕ+} {n m : ℕ}

private def rectangle [NeZero m] (p : Bool → Label n m d) (u : Rect n m d b) : ℝ :=
  cylinder β u * ∏ s, cover β (p s) (horizontal u (!s))

private theorem sum_interior [NeZero m] (p : Marks n m d) :
    (∑ U : Grid n m d b, interior β p U) =
      ∏ r, ∏ t, ∑ u : Rect n m d b, rectangle β (fun s => p s r t) u := by
  change (∑ U : Grid n m d b, ∏ r, ∏ t, rectangle β (fun s => p s r t) (U r t)) = _
  calc
    _ = ∏ r, ∑ U : Bool → Rect n m d b, ∏ t, rectangle β (fun s => p s r t) (U t) :=
      (Fintype.prod_sum _).symm
    _ = _ := Finset.prod_congr rfl fun r _ => (Fintype.prod_sum _).symm

private def singleHalf (d b : ℕ+) (L g n : ℕ) [NeZero (2*L+2*g)] :
    Matrix (F (Active d L n)) (F (Active d L n)) ℝ :=
  Matrix.of fun u v => ∏ t, ∑ w : Rect n (2*L+2*g) d b,
    rectangle β (fun s => halfMarks L g u v s t) w

variable (d a b c : ℕ+) (L g n : ℕ) [NeZero (2*L+2*g)]

theorem row_product :
    let e := innerLabels d a b c L n
    let D := surface (alternate d a) (alternate b c) four
    let P := (Time.active (Strip.Board.Double.layer β D n) L g).submatrix (e.prodCongr e) (e.prodCongr e)
    let I := Active d L n
    ∃ X : Matrix (F I) (F I) ℝ, P.submatrix (face I 2) (face I 2) = X ⊗ₖ X := by
  dsimp only
  refine ⟨singleHalf β d b L g n, Matrix.ext fun ⟨u₁,u₂⟩ ⟨v₁,v₂⟩ => ?_⟩
  rw [Matrix.submatrix_apply, inner_entry β d a b c L g, sum_interior, kronecker_apply]
  simp_rw [row_marks]
  rw [Fintype.prod_bool]
  exact mul_comm _ _

theorem column_product :
    let e := innerLabels d a b c L n
    let D := surface (alternate d a) (alternate b c) four
    let P := (Time.active (Strip.Board.Double.layer β D n) L g).submatrix (e.prodCongr e) (e.prodCongr e)
    let I := Active d L n
    ∃ X : Matrix (F I) (F I) ℝ, P.submatrix (face I 3) (face I 3) = X ⊗ₖ X := by
  dsimp only
  refine ⟨singleHalf β d b L g n, Matrix.ext fun ⟨u₁,u₂⟩ ⟨v₁,v₂⟩ => ?_⟩
  rw [Matrix.submatrix_apply, inner_entry β d a b c L g, sum_interior, kronecker_apply]
  simp_rw [column_marks]
  rw [Finset.prod_comm, Fintype.prod_bool]
  exact mul_comm _ _

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Tile
end
