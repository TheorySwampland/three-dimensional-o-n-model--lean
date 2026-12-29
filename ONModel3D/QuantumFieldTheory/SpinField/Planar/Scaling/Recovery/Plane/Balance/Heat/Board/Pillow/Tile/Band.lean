module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Strip.Quad
import Mathlib.Tactic.Ring

/-! Open the four bands at the horizontal mirror. Each end consists
of a complete row of gaps and corners. Its active label and its
transverse bonds are independent of the height of the bands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile

open Space Finset
open scoped Classical

set_option synthInstance.maxSize 1024

abbrev Row (n : ℕ) (T d a c : ℕ+) :=
  (Bool → Rect n T.val d c) × (Bool → Rect n T.val a c)

variable {n : ℕ} {T d a b c : ℕ+}

def rowWeight (p : Bool → Bool → Label n T.val d) (x : Row n T d a c) : ℝ :=
  belt x.1 x.2 * opening p x.1

def bandRows (x : Row n T d a c) : Quad (Line n T.val a) :=
  fun r z => horizontal (x.2 z) r

def bandRead (n : ℕ) (T d a c : ℕ+) (p : Bool → Bool → Label n T.val d)
    (i : Quad (Line n T.val a)) : ℝ :=
  ∑ x : Row n T d a c, rowWeight p x *
    Space.pack (fun r z => openEdge (bandRows x r z)) i

private def rows (n : ℕ) (T d a c : ℕ+) :
    Grid n T.val d c × Grid n T.val a c ≃ Row n T d a c × Row n T d a c :=
  (Equiv.arrowProdEquivProdArrow Bool (fun _ => Bool → Rect n T.val d c)
    (fun _ => Bool → Rect n T.val a c)).symm.trans (Equiv.boolArrowEquivProd _)

private theorem row_product_eq (p : Marks n T.val d) (x y : Row n T d a c) (A : Grid n T.val a b) :
    exterior p (A,(rows n T d a c).symm (x,y)) =
      rowWeight (p false) x * rowWeight (p true) y *
        (∏ r, ∏ z, cylinder (A r z) * Space.join (horizontal (A r z) true) (bandRows x r z) *
          Space.join (horizontal (A r z) false) (bandRows y r z)) := by
  let V := (rows n T d a c).symm (x,y)
  have hq : (∏ s, belt (V.1 s) (V.2 s) * opening (p s) (V.1 s)) =
      rowWeight (p false) x * rowWeight (p true) y := by
    rw [Fintype.prod_bool,mul_comm]
    rfl
  have hu (r : Bool) :
      (∏ s, ∏ z, Space.join (horizontal (A r z) (!s)) (horizontal (V.2 s z) r)) =
      (∏ z, Space.join (horizontal (A r z) true) (bandRows x r z)) *
      (∏ z, Space.join (horizontal (A r z) false) (bandRows y r z)) := by
    rw [Fintype.prod_bool,mul_comm]
    rfl
  change exterior p (A,V) = _
  unfold exterior
  dsimp only
  rw [hq]
  simp only [hu,Finset.prod_mul_distrib]
  ring

private theorem rows_sum (p : Marks n T.val d) :
    (∑ U : Outer n T.val d a b c, exterior p U) =
      ∑ x : Row n T d a c, ∑ y : Row n T d a c, ∑ A : Grid n T.val a b,
        exterior p (A,(rows n T d a c).symm (x,y)) := by
  rw [Fintype.sum_prod_type,Finset.sum_comm,← (rows n T d a c).symm.sum_comp,
    Fintype.sum_prod_type]

theorem band_pairing (n : ℕ) (T d a b c : ℕ+) (p : Marks n T.val d) :
    Space.pairing (twins (twins (strip n T a)) ^ b.val)
      (bandRead n T d a c (p false)) (bandRead n T d a c (p true)) =
      ∑ U : Outer n T.val d a b c, exterior p U := by
  unfold bandRead
  refine (pairing_sum _ (rowWeight (T := T) (a := a) (c := c) (p false))
    (rowWeight (T := T) (a := a) (c := c) (p true))
    (fun x => Space.pack (fun r z => openEdge (bandRows x r z)))
    (fun y => Space.pack (fun r z => openEdge (bandRows y r z)))).trans ?_
  rw [rows_sum (T := T)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [quad_join n T a b (bandRows x) (bandRows y),Finset.mul_sum]
  exact Finset.sum_congr rfl fun A _ => (row_product_eq (T := T) p x y A).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile
end
