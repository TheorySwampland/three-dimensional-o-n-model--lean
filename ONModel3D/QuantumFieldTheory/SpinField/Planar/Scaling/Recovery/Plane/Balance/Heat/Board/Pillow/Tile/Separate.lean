module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Turn
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The two spatial splittings of the inner pillow density into identical factors. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile

open Pressure.Thermal.Pillow (alternate four)
open Matrix Space Optimize
open scoped Classical Kronecker

set_option synthInstance.maxSize 1024

variable {d b : ℕ+} {n m : ℕ}

private def rectangle [NeZero m] (p : Bool → Label n m d) (u : Rect n m d b) : ℝ :=
  cylinder u * ∏ s, cover (p s) (horizontal u (!s))

private theorem sum_interior [NeZero m] (p : Marks n m d) :
    (∑ U : Grid n m d b, interior p U) =
      ∏ r, ∏ t, ∑ u : Rect n m d b, rectangle (fun s => p s r t) u := by
  change (∑ U : Grid n m d b, ∏ r, ∏ t, rectangle (fun s => p s r t) (U r t)) = _
  calc
    _ = ∏ r, ∑ U : Bool → Rect n m d b, ∏ t, rectangle (fun s => p s r t) (U t) :=
      (Fintype.prod_sum _).symm
    _ = _ := Finset.prod_congr rfl fun r _ => (Fintype.prod_sum _).symm

private def halfMarks (L g : ℕ) (u v : F (Active d L n)) (s q : Bool) :
    Label n (2*L+2*g) d :=
  fun i => Time.loop L g
    (fun j => (pick u false s q j i,pick v false s q j i))
    (fun j => (pick u true s q j i,pick v true s q j i))

private theorem row_marks (L g : ℕ) (u v : G (Active d L n)) (s r t : Bool) :
    marks L g (face (Active d L n) 2 u) (face (Active d L n) 2 v) s r t =
      halfMarks L g (if r then u.2 else u.1) (if r then v.2 else v.1) s t := by
  have hleft (w : G (Active d L n)) :
      pick (face (Active d L n) 2 w).1 s r t = pick (if r then w.2 else w.1) false s t :=
    pick_face w 2 false s r t
  have hright (w : G (Active d L n)) :
      pick (face (Active d L n) 2 w).2 s r t = pick (if r then w.2 else w.1) true s t :=
    pick_face w 2 true s r t
  funext i k
  unfold marks halfMarks
  rw [hleft u, hleft v, hright u, hright v]

private theorem column_marks (L g : ℕ) (u v : G (Active d L n)) (s r t : Bool) :
    marks L g (face (Active d L n) 3 u) (face (Active d L n) 3 v) s r t =
      halfMarks L g (if t then u.2 else u.1) (if t then v.2 else v.1) s r := by
  have hleft (w : G (Active d L n)) :
      pick (face (Active d L n) 3 w).1 s r t = pick (if t then w.2 else w.1) false s r :=
    pick_face w 3 false s r t
  have hright (w : G (Active d L n)) :
      pick (face (Active d L n) 3 w).2 s r t = pick (if t then w.2 else w.1) true s r :=
    pick_face w 3 true s r t
  funext i k
  unfold marks halfMarks
  rw [hleft u, hleft v, hright u, hright v]

private def singleHalf (d b : ℕ+) (L g n : ℕ) [NeZero (2*L+2*g)] :
    Matrix (F (Active d L n)) (F (Active d L n)) ℝ :=
  Matrix.of fun u v => ∏ t, ∑ w : Rect n (2*L+2*g) d b,
    rectangle (fun s => halfMarks L g u v s t) w

variable (d a b c : ℕ+) (L g n : ℕ) [NeZero (2*L+2*g)]

theorem row_product :
    let e := innerLabels d a b c L n
    let D := surface (alternate d a) (alternate b c) four
    let P := (Time.active (D.layer n) L g).submatrix (e.prodCongr e) (e.prodCongr e)
    let I := Active d L n
    ∃ X : Matrix (F I) (F I) ℝ, P.submatrix (face I 2) (face I 2) = X ⊗ₖ X := by
  dsimp only
  refine ⟨singleHalf d b L g n, Matrix.ext fun ⟨u₁,u₂⟩ ⟨v₁,v₂⟩ => ?_⟩
  rw [Matrix.submatrix_apply, inner_entry d a b c L g, sum_interior, kronecker_apply]
  simp_rw [row_marks]
  rw [Fintype.prod_bool]
  exact mul_comm _ _

theorem column_product :
    let e := innerLabels d a b c L n
    let D := surface (alternate d a) (alternate b c) four
    let P := (Time.active (D.layer n) L g).submatrix (e.prodCongr e) (e.prodCongr e)
    let I := Active d L n
    ∃ X : Matrix (F I) (F I) ℝ, P.submatrix (face I 3) (face I 3) = X ⊗ₖ X := by
  dsimp only
  refine ⟨singleHalf d b L g n, Matrix.ext fun ⟨u₁,u₂⟩ ⟨v₁,v₂⟩ => ?_⟩
  rw [Matrix.submatrix_apply, inner_entry d a b c L g, sum_interior, kronecker_apply]
  simp_rw [column_marks]
  rw [Finset.prod_comm, Fintype.prod_bool]
  exact mul_comm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile
end
