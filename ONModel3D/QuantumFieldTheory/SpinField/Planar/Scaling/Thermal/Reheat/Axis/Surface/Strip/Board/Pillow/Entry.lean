module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Connect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Interior
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Exterior
import Mathlib.Tactic.Ring

/-! Write both thermal amplitudes as sums over a common family of reflected rectangles. -/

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

open Optimize

set_option synthInstance.maxSize 1024

variable {n m : ℕ} {d a b c : ℕ+}

theorem relabelled {X I : Type} [Fintype X] [e : DecidableEq X] (D : Double X)
    (L g : ℕ) [NeZero (2*L+2*g)] (E : I ≃ (Fin L → D.Ports n 1)) (u v : I × I) :
    (Time.active (Strip.Board.Double.layer β D n) L g).submatrix (E.prodCongr E) (E.prodCongr E) u v =
      ∑ x, Strip.Board.Double.columns β D n (2*L+2*g) (Time.loop L g
        (fun j => (E u.1 j,E v.1 j)) (fun j => (E u.2 j,E v.2 j))) x := by
  rw [show e = Classical.typeDecidableEq X from Subsingleton.elim _ _]
  exact Strip.Board.Double.active_columns β D n L g (E u.1) (E u.2) (E v.1) (E v.2)

variable [NeZero m]

def interior (p : Marks n m d) (U : Grid n m d b) : ℝ :=
  ∏ r, ∏ t, cylinder β (U r t) *
    ∏ s, cover β (p s r t) (horizontal (U r t) (!s))

def belt (B : Bool → Rect n m d c) (C : Bool → Rect n m a c) : ℝ :=
  (∏ t, body β (B t)) * (∏ z, body β (C z)) *
    ∏ t, ∏ z, Strip.Board.Space.join β (vertical (B t) (!z)) (vertical (C z) t)

def opening (p : Bool → Bool → Label n m d) (B : Bool → Rect n m d c) : ℝ :=
  ∏ t, ∏ r, cover β (p r t) (horizontal (B t) r)

def exterior (p : Marks n m d) (U : Outer n m d a b c) : ℝ :=
  (∏ r, ∏ z, cylinder β (U.1 r z)) *
  (∏ s, belt β (U.2.1 s) (U.2.2 s) * opening β (p s) (U.2.1 s)) *
  (∏ r, ∏ s, ∏ z, Strip.Board.Space.join β (horizontal (U.1 r z) (!s)) (horizontal (U.2.2 s z) r))

variable (d a b c)
local notation "W" => alternate d a
local notation "H" => alternate b c

theorem product_inner (p : Fin m → (surface W H four).Signs n 1) (v : Pieces W H four n m) :
    (∏ i, weight β W H four p v i) =
      interior β (innerMark d a b c p) (arrangeInner d a b c n m v) := by
  rw [← Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.inner.prod_comp,Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun t _ =>
    congrArg₂ (· * ·) (hole_cylinder β d a b c v r t) (hole_faces β d a b c p v r t)

theorem sum_inner (p : Fin m → (surface W H four).Signs n 1) :
    (∑ u, Strip.Board.Double.columns β (surface W H four) n m p u) =
      ∑ U : Grid n m d b, interior β (innerMark d a b c p) U := by
  let e := (pieces W H four).trans (arrangeInner d a b c n m)
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun u _ =>
    (columns_eq β W H four p u).trans (product_inner β d a b c p _)

omit [NeZero m] in
theorem inner_entry (L g : ℕ) [NeZero (2*L+2*g)] (u v : G (Active d L n)) :
    let e := innerLabels d a b c L n
    let D := surface W H four
    (Time.active (Strip.Board.Double.layer β D n) L g).submatrix (e.prodCongr e) (e.prodCongr e) u v =
      ∑ U : Grid n (2*L+2*g) d b, interior β (marks L g u v) U := by
  intro e D
  rw [relabelled β D L g e u v,sum_inner]
  have he : innerMark d a b c
      (Time.loop L g (fun j => (e u.1 j,e v.1 j)) (fun j => (e u.2 j,e v.2 j))) =
      marks L g u v := by
    funext s r t i k
    exact inside_mark d a b c L g n u.1 u.2 v.1 v.2 s r t i k
  rw [he]

private theorem splitting (p : Fin m → (surface W H fourᶜ).Signs n 1)
    (v : Pieces W H fourᶜ n m) :
    (∏ i, weight β W H fourᶜ p v i) =
      (∏ r, ∏ z, body β (v (band r z)) * xFace β W H fourᶜ v (band r z)) *
      (∏ s, ∏ t, body β (v (gap s t))) * (∏ s, ∏ z, body β (v (corner s z))) *
      ((∏ s, ∏ t, xFace β W H fourᶜ v (gap s t)) * (∏ s, ∏ z, xFace β W H fourᶜ v (corner s z))) *
      (∏ s, ∏ t, yFace β W H fourᶜ p v (gap s t)) *
      ((∏ r, ∏ z, yFace β W H fourᶜ p v (band r z)) *
        (∏ s, ∏ z, yFace β W H fourᶜ p v (corner s z))) := by
  rw [split_outer]
  simp only [weight,Finset.prod_mul_distrib]
  ring

theorem product_outer (p : Fin m → (surface W H fourᶜ).Signs n 1)
    (v : Pieces W H fourᶜ n m) :
    (∏ i, weight β W H fourᶜ p v i) =
      exterior β (outerMark d a b c p) (arrangeOuter d a b c n m v) := by
  rw [splitting,connect_y,connect_x]
  simp only [band_cylinder,gap_faces,gap_body,corner_body,exterior,belt,opening,
    Finset.prod_mul_distrib]
  ring

theorem sum_outer (p : Fin m → (surface W H fourᶜ).Signs n 1) :
    (∑ u, Strip.Board.Double.columns β (surface W H fourᶜ) n m p u) =
      ∑ U : Outer n m d a b c, exterior β (outerMark d a b c p) U := by
  let e := (pieces W H fourᶜ).trans (arrangeOuter d a b c n m)
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun u _ =>
    (columns_eq β W H fourᶜ p u).trans (product_outer β d a b c p _)

omit [NeZero m] in
theorem outer_entry (L g : ℕ) [NeZero (2*L+2*g)] (u v : G (Active d L n)) :
    let e := outerLabels d a b c L n
    let D := surface W H fourᶜ
    (Time.active (Strip.Board.Double.layer β D n) L g).submatrix (e.prodCongr e) (e.prodCongr e) u v =
      ∑ U : Outer n (2*L+2*g) d a b c, exterior β (marks L g u v) U := by
  intro e D
  rw [relabelled β D L g e u v,sum_outer]
  have he : outerMark d a b c
      (Time.loop L g (fun j => (e u.1 j,e v.1 j)) (fun j => (e u.2 j,e v.2 j))) =
      marks L g u v := by
    funext s r t i k
    exact outside_mark d a b c L g n u.1 u.2 v.1 v.2 s r t i k
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Tile
end
