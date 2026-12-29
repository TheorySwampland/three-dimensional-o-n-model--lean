module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Four.Full.Seam
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Exterior

/-! Split the full path into the complementary base and the four deleted regions. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Balance.Heat.Board Balance.Heat.Board.Space Balance.Heat.Board.Pillow.Tile
open Pressure.Thermal.Pillow (alternate four fourSize)
open scoped Classical

private theorem split_tiles (f : Pressure.Thermal.Pillow.Tile fourSize → ℝ) :
    (∏ i, f i) =
      ((∏ r, ∏ t, f (hole r t).val) * (∏ r, ∏ z, f (band r z).val)) *
      ((∏ s, ∏ t, f (gap s t).val) * (∏ s, ∏ z, f (corner s z).val)) := by
  rw [← Finset.prod_mul_prod_compl four f, ← Finset.prod_coe_sort four f,
    ← Finset.prod_coe_sort fourᶜ f]
  conv_lhs =>
    lhs
    rw [← Pillow.Tile.inner.prod_comp, Fintype.prod_prod_type]
  rw [split_outer]
  simp only [inner_apply]
  ac_rfl

private theorem x_incident (f : Bool → Bool → Bool → ℝ) :
    (∏ r, ∏ t, f r t (!t)) * (∏ r, ∏ z, f r (!z) (!z)) =
      ∏ r, ∏ t, ∏ s, f r t s := by
  simp only [Fintype.prod_bool, Bool.not_true, Bool.not_false]
  ac_rfl

private theorem y_incident (f : Bool → Bool → Bool → ℝ) :
    (∏ r, ∏ t, f r t (!r)) * (∏ s, ∏ t, f (!s) t (!s)) =
      ∏ r, ∏ t, ∏ s, f r t s := by
  simp only [Fintype.prod_bool, Bool.not_true, Bool.not_false]
  ac_rfl

variable (d a u c : ℕ+) {n : ℕ} {S : ℕ+}

local notation "W" => alternate d a
local notation "H" => alternate u c

private theorem retain_x (v : All W H n S) (i : ↥(fourᶜ))
    (hn : (i.val.1+1,i.val.2) ∈ fourᶜ) (hp : (i.val.1 + -1,i.val.2) ∈ fourᶜ) :
    fullX v i.val = Pillow.xFace W H fourᶜ (fun i => v i.val) i := by
  rw [Pillow.xFace, dite_eq_left hn, ite_eq_left hp, mul_one]
  rfl

private theorem retain_y (v : All W H n S) (i : ↥(fourᶜ))
    (hn : (i.val.1,i.val.2+1) ∈ fourᶜ) (hp : (i.val.1,i.val.2 + -1) ∈ fourᶜ) :
    fullY v i.val =
      Pillow.yFace W H fourᶜ (n := n) (m := S.val) (fun _ => none) (fun i => v i.val) i := by
  rw [Pillow.yFace, dite_eq_left hn, ite_eq_left hp, mul_one]
  rfl

private theorem body_product (v : All W H n S) :
    let g := grid d a u c n S v
    (∏ i, body (v i)) =
      ((∏ r, ∏ t, body (g.1 r t)) * (∏ r, ∏ z, body (g.2.1 r z))) *
        ((∏ s, ∏ t, body (g.2.2.1 s t)) * (∏ s, ∏ z, body (g.2.2.2 s z))) := by
  dsimp only
  have hh (r t : Bool) : body (v (hole r t).val) = body ((grid d a u c n S v).1 r t) := by
    rw [grid_inner, array_hole]
    exact ((turn_oriented d a t).body (turn_oriented u c r) (v (hole r t).val)).symm
  have hb (r z : Bool) : body (v (band r z).val) = body ((grid d a u c n S v).2.1 r z) := by
    rw [grid_outer, array_band]
    exact ((turnOdd_oriented d a z).body (turn_oriented u c r) (v (band r z).val)).symm
  have hg (s t : Bool) : body (v (gap s t).val) = body ((grid d a u c n S v).2.2.1 s t) :=
    gap_body d a u c (fun i => v i.val) s t
  have hc (s z : Bool) : body (v (corner s z).val) = body ((grid d a u c n S v).2.2.2 s z) :=
    corner_body d a u c (fun i => v i.val) s z
  rw [split_tiles]
  simp only [hh, hb, hg, hc]

private theorem x_product (v : All W H n S) :
    let g := grid d a u c n S v
    (∏ i, fullX v i) =
      (∏ r, ∏ t, ∏ s, join (vertical (g.1 r t) s) ((outsideEnds (S:=S) g.2 r t).x s)) *
        ∏ s, ∏ t, ∏ z, join (vertical (g.2.2.1 s t) (!z)) (vertical (g.2.2.2 s z) t) := by
  dsimp only
  let g := grid d a u c n S v
  have h (s t : Bool) : fullX v (gap s t).val = Pillow.xFace W H fourᶜ (fun i => v i.val) (gap s t) :=
    retain_x d a u c v (gap s t) (by cases s <;> cases t <;> decide) (by cases s <;> cases t <;> decide)
  have h' (s z : Bool) : fullX v (corner s z).val =
      Pillow.xFace W H fourᶜ (fun i => v i.val) (corner s z) :=
    retain_x d a u c v (corner s z) (by cases s <;> cases z <;> decide) (by cases s <;> cases z <;> decide)
  rw [split_tiles]
  refine congrArg₂ (· * ·) ?_ ?_
  · simp only [hole_x, band_x]
    exact x_incident (fun r t s => join (vertical (g.1 r t) s) ((outsideEnds (S:=S) g.2 r t).x s))
  · simp only [h, h']
    exact connect_x d a u c (fun i => v i.val)

private theorem y_product (v : All W H n S) :
    let g := grid d a u c n S v
    (∏ i, fullY v i) =
      (∏ r, ∏ t, ∏ s, join (horizontal (g.1 r t) s) ((outsideEnds (S:=S) g.2 r t).y s)) *
        ∏ r, ∏ s, ∏ z, join (horizontal (g.2.1 r z) (!s)) (horizontal (g.2.2.2 s z) r) := by
  dsimp only
  let g := grid d a u c n S v
  let yf (i : ↥(fourᶜ)) :=
    Pillow.yFace W H fourᶜ (n := n) (m := S.val) (fun _ => none) (fun i => v i.val) i
  have h (r z : Bool) : fullY v (band r z).val = yf (band r z) :=
    retain_y d a u c v (band r z) (by cases r <;> cases z <;> decide) (by cases r <;> cases z <;> decide)
  have h' (s z : Bool) : fullY v (corner s z).val = yf (corner s z) :=
    retain_y d a u c v (corner s z) (by cases s <;> cases z <;> decide) (by cases s <;> cases z <;> decide)
  rw [split_tiles]
  calc
    _ = ((∏ r, ∏ t, fullY v (hole r t).val) * (∏ s, ∏ t, fullY v (gap s t).val)) *
        ((∏ r, ∏ z, fullY v (band r z).val) * (∏ s, ∏ z, fullY v (corner s z).val)) := by ac_rfl
    _ = _ := by
      refine congrArg₂ (· * ·) ?_ ?_
      · simp only [hole_y, gap_y]
        exact y_incident (fun r t s => join (horizontal (g.1 r t) s) ((outsideEnds (S:=S) g.2 r t).y s))
      · simp only [h, h']
        exact connect_y d a u c (fun _ => none) (fun i => v i.val)

theorem full_four (v : All W H n S) :
    let g := grid d a u c n S v
    full v = base (S:=S) g.2 * ∏ r, ∏ t, removed (g.1 r t) (outsideEnds (S:=S) g.2 r t) := by
  intro g
  change (∏ i, body (v i) * fullX v i * fullY v i) = _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, body_product, x_product, y_product]
  simp only [g, base, belt, removed, Finset.prod_mul_distrib]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
end
