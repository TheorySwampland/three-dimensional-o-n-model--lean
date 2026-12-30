module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Connect
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Exterior
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Four.Full

/-! Integrating the four charged rectangles leaves the common complementary weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Mark

open Equator.Loop.Time.Light
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Heat.Board.Space (Rect Line Label vertical horizontal endpoint)
open Strip.Board.Space (inside body cover idle join cylinder line_product)
open scoped Classical

variable (β : Length.Band)

open Planar.Recovery.Plane.Pressure.Thermal.Pillow (alternate four fourSize FourIndex)
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile
open Planar.Recovery.Plane.Defect.Mark
  (All grid grid_x grid_y grid_hole grid_inner grid_outer outsideEnds Ends)
open Strip.Board.Space (join_comp join_comm oriented_body)

open Planar.Recovery.Plane.Defect.Mark (split_tiles x_incident y_incident)

set_option synthInstance.maxSize 2048

variable (d a u c : ℕ+) {n : ℕ} {S : ℕ+}

local notation "W" => alternate d a
local notation "H" => alternate u c

private theorem retain_x (v : All W H n S) (i : ↥(fourᶜ))
    (hn : (i.val.1+1,i.val.2) ∈ fourᶜ) (hp : (i.val.1 + -1,i.val.2) ∈ fourᶜ) :
    fullX β v i.val = Strip.Board.Pillow.xFace β W H fourᶜ (fun i => v i.val) i := by
  rw [Strip.Board.Pillow.xFace, dite_eq_left hn, ite_eq_left hp, mul_one]
  rfl

private theorem retain_y (v : All W H n S) (i : ↥(fourᶜ))
    (hn : (i.val.1,i.val.2+1) ∈ fourᶜ) (hp : (i.val.1,i.val.2 + -1) ∈ fourᶜ) :
    fullY β v i.val =
      Strip.Board.Pillow.yFace β W H fourᶜ (n := n) (m := S.val) (fun _ => none) (fun i => v i.val) i := by
  rw [Strip.Board.Pillow.yFace, dite_eq_left hn, ite_eq_left hp, mul_one]
  rfl

private theorem body_product (v : All W H n S) :
    let g := grid d a u c n S v
    (∏ i, body β (v i)) =
      ((∏ r, ∏ t, body β (g.1 r t)) * (∏ r, ∏ z, body β (g.2.1 r z))) *
        ((∏ s, ∏ t, body β (g.2.2.1 s t)) * (∏ s, ∏ z, body β (g.2.2.2 s z))) := by
  dsimp only
  have hh (r t : Bool) : body β (v (hole r t).val) = body β ((grid d a u c n S v).1 r t) := by
    rw [grid_inner, array_hole]
    exact (oriented_body β (turn_oriented d a t) (turn_oriented u c r) (v (hole r t).val)).symm
  have hb (r z : Bool) : body β (v (band r z).val) = body β ((grid d a u c n S v).2.1 r z) := by
    rw [grid_outer, array_band]
    exact (oriented_body β (turnOdd_oriented d a z) (turn_oriented u c r) (v (band r z).val)).symm
  have hg (s t : Bool) : body β (v (gap s t).val) = body β ((grid d a u c n S v).2.2.1 s t) :=
    Strip.Board.Pillow.Tile.gap_body β d a u c (fun i => v i.val) s t
  have hc (s z : Bool) : body β (v (corner s z).val) = body β ((grid d a u c n S v).2.2.2 s z) :=
    Strip.Board.Pillow.Tile.corner_body β d a u c (fun i => v i.val) s z
  rw [split_tiles]
  simp only [hh, hb, hg, hc]

private theorem x_product (v : All W H n S) :
    let g := grid d a u c n S v
    (∏ i, fullX β v i) =
      (∏ r, ∏ t, ∏ s, join β (vertical (g.1 r t) s) ((outsideEnds (S:=S) g.2 r t).x s)) *
        ∏ s, ∏ t, ∏ z, join β (vertical (g.2.2.1 s t) (!z)) (vertical (g.2.2.2 s z) t) := by
  dsimp only
  let g := grid d a u c n S v
  have h (s t : Bool) : fullX β v (gap s t).val = Strip.Board.Pillow.xFace β W H fourᶜ (fun i => v i.val) (gap s t) :=
    retain_x β d a u c v (gap s t) (by cases s <;> cases t <;> decide) (by cases s <;> cases t <;> decide)
  have h' (s z : Bool) : fullX β v (corner s z).val =
      Strip.Board.Pillow.xFace β W H fourᶜ (fun i => v i.val) (corner s z) :=
    retain_x β d a u c v (corner s z) (by cases s <;> cases z <;> decide) (by cases s <;> cases z <;> decide)
  rw [split_tiles]
  refine congrArg₂ (· * ·) ?_ ?_
  · simp only [hole_x, band_x]
    exact x_incident (fun r t s => join β (vertical (g.1 r t) s) ((outsideEnds (S:=S) g.2 r t).x s))
  · simp only [h, h']
    exact Strip.Board.Pillow.Tile.connect_x β d a u c (fun i => v i.val)

private theorem y_product (v : All W H n S) :
    let g := grid d a u c n S v
    (∏ i, fullY β v i) =
      (∏ r, ∏ t, ∏ s, join β (horizontal (g.1 r t) s) ((outsideEnds (S:=S) g.2 r t).y s)) *
        ∏ r, ∏ s, ∏ z, join β (horizontal (g.2.1 r z) (!s)) (horizontal (g.2.2.2 s z) r) := by
  dsimp only
  let g := grid d a u c n S v
  let yf (i : ↥(fourᶜ)) :=
    Strip.Board.Pillow.yFace β W H fourᶜ (n := n) (m := S.val) (fun _ => none) (fun i => v i.val) i
  have h (r z : Bool) : fullY β v (band r z).val = yf (band r z) :=
    retain_y β d a u c v (band r z) (by cases r <;> cases z <;> decide) (by cases r <;> cases z <;> decide)
  have h' (s z : Bool) : fullY β v (corner s z).val = yf (corner s z) :=
    retain_y β d a u c v (corner s z) (by cases s <;> cases z <;> decide) (by cases s <;> cases z <;> decide)
  rw [split_tiles]
  calc
    _ = ((∏ r, ∏ t, fullY β v (hole r t).val) * (∏ s, ∏ t, fullY β v (gap s t).val)) *
        ((∏ r, ∏ z, fullY β v (band r z).val) * (∏ s, ∏ z, fullY β v (corner s z).val)) := by ac_rfl
    _ = _ := by
      refine congrArg₂ (· * ·) ?_ ?_
      · simp only [hole_y, gap_y]
        exact y_incident (fun r t s => join β (horizontal (g.1 r t) s) ((outsideEnds (S:=S) g.2 r t).y s))
      · simp only [h, h']
        exact Strip.Board.Pillow.Tile.connect_y β d a u c (fun _ => none) (fun i => v i.val)

theorem full_four (v : All W H n S) :
    let g := grid d a u c n S v
    full β v = base β (S:=S) g.2 * ∏ r, ∏ t, removed β (g.1 r t) (outsideEnds (S:=S) g.2 r t) := by
  intro g
  change (∏ i, body β (v i) * fullX β v i * fullY β v i) = _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, body_product, x_product, y_product]
  simp only [g, base, Strip.Board.Pillow.Tile.belt, removed, Finset.prod_mul_distrib]
  ac_rfl

theorem grid_total (h : Ends n S d u → ℝ) :
    (∑ v : All W H n S, full β v *
      (∏ r, ∏ t, charge β h ((grid d a u c n S v).1 r t)
        (outsideEnds (S := S) (grid d a u c n S v).2 r t))) =
    ∑ U : Outer n S.val d a u c, supplied β h U := by
  let f (A : Grid n S.val d u) (U : Outer n S.val d a u c) :=
    (base β (S := S) U * (∏ r, ∏ t, removed β (A r t) (outsideEnds (S := S) U r t))) *
      ∏ r, ∏ t, charge β h (A r t) (outsideEnds (S := S) U r t)
  calc
    _ = ∑ v : Grid n S.val d u × Outer n S.val d a u c, f v.1 v.2 := by
      refine Fintype.sum_equiv (grid d a u c n S) _ _ fun v => ?_
      dsimp only [f]
      rw [full_four β d a u c v]
    _ = _ := by
      rw [Fintype.sum_prod_type_right']
      exact Finset.sum_congr rfl fun U _ => integrate_four β h U

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Mark
end
