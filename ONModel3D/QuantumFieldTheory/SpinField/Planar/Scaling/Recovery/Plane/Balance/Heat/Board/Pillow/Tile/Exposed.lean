module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Rim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Strip.Path
import Mathlib.Tactic.Ring

/-! In each row the holes and the neighbouring bands have idle
vertical boundaries. The holes and the complementary gaps have the
two distinct labelled horizontal boundaries. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile

open Pressure.Thermal.Pillow (alternate four)
open Space
variable (d a b c : ℕ+) {n m : ℕ}
local notation "W" => alternate d a
local notation "H" => alternate b c

private theorem idle_pair {w h w' h' : ℕ+} [NeZero m] {t r : Bool}
    {e : Fin w.val ≃ Fin w'.val} {f : Fin h.val ≃ Fin h'.val}
    (he : Oriented t e) (hf : Oriented r f) (x : Rect n m w' h') :
    body x * (idle (vertical x true) * idle (vertical x false)) =
      cylinder (fun i j => x (e i) (f j)) := by
  rw [cylinder,he.body hf x,he.vertical f x false,he.vertical f x true,idle_comp,idle_comp]
  cases t <;> simp only [Bool.xor_true,Bool.xor_false,Bool.not_true,Bool.not_false] <;> ring

theorem hole_cylinder [NeZero m] (v : Pieces W H four n m) (r t : Bool) :
    body (v (hole r t)) * xFace W H four v (hole r t) =
      cylinder (arrangeInner d a b c n m v r t) := by
  have hp : ((hole r t).val.1 + 1,(hole r t).val.2) ∉ four := by cases t <;> cases r <;> decide
  have hm : ((hole r t).val.1 + -1,(hole r t).val.2) ∉ four := by cases t <;> cases r <;> decide
  rw [array_hole,xFace,dite_eq_right hp,ite_eq_right hm]
  exact idle_pair (turn_oriented d a t) (turn_oriented b c r) (v (hole r t))

theorem band_cylinder [NeZero m] (v : Pieces W H fourᶜ n m) (r z : Bool) :
    body (v (band r z)) * xFace W H fourᶜ v (band r z) =
      cylinder ((arrangeOuter d a b c n m v).1 r z) := by
  have hp : ((band r z).val.1 + 1,(band r z).val.2) ∉ fourᶜ := by cases z <;> cases r <;> decide
  have hm : ((band r z).val.1 + -1,(band r z).val.2) ∉ fourᶜ := by cases z <;> cases r <;> decide
  rw [array_band,xFace,dite_eq_right hp,ite_eq_right hm]
  exact idle_pair (turnOdd_oriented d a z) (turn_oriented b c r) (v (band r z))

theorem hole_faces (p : Fin m → (surface W H four).Signs n 1)
    (v : Pieces W H four n m) (r t : Bool) :
    yFace W H four p v (hole r t) =
      ∏ s, cover (innerMark d a b c p s r t) (horizontal (arrangeInner d a b c n m v r t) (!s)) := by
  have hp : ((hole r t).val.1,(hole r t).val.2 + 1) ∉ four := by cases t <;> cases r <;> decide
  have hm : ((hole r t).val.1,(hole r t).val.2 + -1) ∉ four := by cases t <;> cases r <;> decide
  rw [yFace,dite_eq_right hp,ite_eq_right hm,Fintype.prod_bool,hole_end,hole_end]
  cases r
  · exact mul_comm _ _
  · rfl

theorem gap_faces (p : Fin m → (surface W H fourᶜ).Signs n 1)
    (v : Pieces W H fourᶜ n m) (s t : Bool) :
    yFace W H fourᶜ p v (gap s t) =
      ∏ r, cover (outerMark d a b c p s r t) (horizontal ((arrangeOuter d a b c n m v).2.1 s t) r) := by
  have hp : ((gap s t).val.1,(gap s t).val.2 + 1) ∉ fourᶜ := by cases t <;> cases s <;> decide
  have hm : ((gap s t).val.1,(gap s t).val.2 + -1) ∉ fourᶜ := by cases t <;> cases s <;> decide
  rw [yFace,dite_eq_right hp,ite_eq_right hm,Fintype.prod_bool,gap_end,gap_end]
  cases s
  · rfl
  · exact mul_comm _ _

theorem gap_body [NeZero m] (v : Pieces W H fourᶜ n m) (s t : Bool) :
    body (v (gap s t)) = body ((arrangeOuter d a b c n m v).2.1 s t) := by
  rw [array_gap]
  exact ((turn_oriented d a t).body (turnOdd_oriented b c s) (v (gap s t))).symm

theorem corner_body [NeZero m] (v : Pieces W H fourᶜ n m) (s z : Bool) :
    body (v (corner s z)) = body ((arrangeOuter d a b c n m v).2.2 s z) := by
  rw [array_corner]
  exact ((turnOdd_oriented d a z).body (turnOdd_oriented b c s) (v (corner s z))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile
