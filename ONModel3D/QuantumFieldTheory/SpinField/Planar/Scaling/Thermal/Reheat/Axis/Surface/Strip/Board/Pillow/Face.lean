module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Rim
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Rim
import Mathlib.Tactic.Ring

/-! Weight of an exposed edge in thermal reflected coordinates. -/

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

variable (d a b c : ℕ+) {n m : ℕ}
local notation "W" => alternate d a
local notation "H" => alternate b c

theorem hole_end (p : Fin m → (surface W H four).Signs n 1) (v : Pieces W H four n m)
    (s r t : Bool) :
    cover β (innerMark d a b c p s r t) (horizontal (arrangeInner d a b c n m v r t) (!s)) =
      cover β (rim W H four p (hole r t) (Bool.xor r (!s)))
        (horizontal (v (hole r t)) (Bool.xor r (!s))) := by
  rw [rim_inner]
  have he : horizontal (arrangeInner d a b c n m v r t) (!s) =
      fun i => horizontal (v (hole r t)) (Bool.xor r (!s)) (turn t d a i) := by
    rw [array_hole]
    exact (turn_oriented b c r).horizontal (turn t d a) (v (hole r t)) (!s)
  rw [he]
  exact cover_comp β (turn t d a) _ _

theorem gap_end (p : Fin m → (surface W H fourᶜ).Signs n 1) (v : Pieces W H fourᶜ n m)
    (s r t : Bool) :
    cover β (outerMark d a b c p s r t) (horizontal ((arrangeOuter d a b c n m v).2.1 s t) r) =
      cover β (rim W H fourᶜ p (gap s t) (Bool.xor s r))
        (horizontal (v (gap s t)) (Bool.xor s r)) := by
  rw [rim_outer]
  have he : horizontal ((arrangeOuter d a b c n m v).2.1 s t) r =
      fun i => horizontal (v (gap s t)) (Bool.xor s r) (turn t d a i) := by
    rw [array_gap]
    exact (turnOdd_oriented b c s).horizontal (turn t d a) (v (gap s t)) r
  rw [he]
  exact cover_comp β (turn t d a) _ _

private theorem idle_pair {w h w' h' : ℕ+} [NeZero m] {t r : Bool}
    {e : Fin w.val ≃ Fin w'.val} {f : Fin h.val ≃ Fin h'.val}
    (he : Oriented t e) (hf : Oriented r f) (x : Rect n m w' h') :
    body β x * (idle β (vertical x true) * idle β (vertical x false)) =
      cylinder β (fun i j => x (e i) (f j)) := by
  rw [cylinder,oriented_body β he hf x,he.vertical f x false,he.vertical f x true,idle_comp,idle_comp]
  cases t <;> simp only [Bool.xor_true,Bool.xor_false,Bool.not_true,Bool.not_false] <;> ring

theorem hole_cylinder [NeZero m] (v : Pieces W H four n m) (r t : Bool) :
    body β (v (hole r t)) * xFace β W H four v (hole r t) =
      cylinder β (arrangeInner d a b c n m v r t) := by
  have hp : ((hole r t).val.1 + 1,(hole r t).val.2) ∉ four := by cases t <;> cases r <;> decide
  have hm : ((hole r t).val.1 + -1,(hole r t).val.2) ∉ four := by cases t <;> cases r <;> decide
  rw [array_hole,xFace,dite_eq_right hp,ite_eq_right hm]
  exact idle_pair β (turn_oriented d a t) (turn_oriented b c r) (v (hole r t))

theorem band_cylinder [NeZero m] (v : Pieces W H fourᶜ n m) (r z : Bool) :
    body β (v (band r z)) * xFace β W H fourᶜ v (band r z) =
      cylinder β ((arrangeOuter d a b c n m v).1 r z) := by
  have hp : ((band r z).val.1 + 1,(band r z).val.2) ∉ fourᶜ := by cases z <;> cases r <;> decide
  have hm : ((band r z).val.1 + -1,(band r z).val.2) ∉ fourᶜ := by cases z <;> cases r <;> decide
  rw [array_band,xFace,dite_eq_right hp,ite_eq_right hm]
  exact idle_pair β (turnOdd_oriented d a z) (turn_oriented b c r) (v (band r z))

theorem hole_faces (p : Fin m → (surface W H four).Signs n 1)
    (v : Pieces W H four n m) (r t : Bool) :
    yFace β W H four p v (hole r t) =
      ∏ s, cover β (innerMark d a b c p s r t) (horizontal (arrangeInner d a b c n m v r t) (!s)) := by
  have hp : ((hole r t).val.1,(hole r t).val.2 + 1) ∉ four := by cases t <;> cases r <;> decide
  have hm : ((hole r t).val.1,(hole r t).val.2 + -1) ∉ four := by cases t <;> cases r <;> decide
  rw [yFace,dite_eq_right hp,ite_eq_right hm,Fintype.prod_bool,hole_end,hole_end]
  cases r
  · exact mul_comm _ _
  · rfl

theorem gap_faces (p : Fin m → (surface W H fourᶜ).Signs n 1)
    (v : Pieces W H fourᶜ n m) (s t : Bool) :
    yFace β W H fourᶜ p v (gap s t) =
      ∏ r, cover β (outerMark d a b c p s r t) (horizontal ((arrangeOuter d a b c n m v).2.1 s t) r) := by
  have hp : ((gap s t).val.1,(gap s t).val.2 + 1) ∉ fourᶜ := by cases t <;> cases s <;> decide
  have hm : ((gap s t).val.1,(gap s t).val.2 + -1) ∉ fourᶜ := by cases t <;> cases s <;> decide
  rw [yFace,dite_eq_right hp,ite_eq_right hm,Fintype.prod_bool,gap_end,gap_end]
  cases s
  · rfl
  · exact mul_comm _ _

theorem gap_body [NeZero m] (v : Pieces W H fourᶜ n m) (s t : Bool) :
    body β (v (gap s t)) = body β ((arrangeOuter d a b c n m v).2.1 s t) := by
  rw [array_gap]
  exact (oriented_body β (turn_oriented d a t) (turnOdd_oriented b c s) (v (gap s t))).symm

theorem corner_body [NeZero m] (v : Pieces W H fourᶜ n m) (s z : Bool) :
    body β (v (corner s z)) = body β ((arrangeOuter d a b c n m v).2.2 s z) := by
  rw [array_corner]
  exact (oriented_body β (turnOdd_oriented d a z) (turnOdd_oriented b c s) (v (corner s z))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Tile
end
