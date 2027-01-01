module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Round
import Mathlib.Tactic.Linarith

/-! Place the original leg on the fine lattice, then translate the
integer site. Distances change by at most one cell per endpoint,
independently of the center and of the chosen radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open Critical Reference
open Stress (position)
open QFTInfra.Foundation (Point radius)

def mesh (r : Spacing) : Spacing := ⟨r.val⁻¹,inv_pos.mpr r.property⟩

def point (p : Site) (r : Spacing) (x : Point 2) := p + Collision.cell (mesh r) x

def mark (p : Site) (τ r : Spacing) (x : Point 2) (i : Fin 2) : Signal.Mark :=
  (point p r x,height τ r,i)

theorem mesh_mul (r : Spacing) : (mesh r).val*r.val = 1 := inv_mul_cancel₀ r.property.ne'

theorem point_upper (p : Site) (r : Spacing) (x : Point 2) :
    ‖point p r x - p‖ ≤ 1+r.val*‖x‖ := by
  rw [point,add_sub_cancel_left]
  apply le_of_mul_le_mul_left _ (mesh r).property
  rw [← TreeJet.Layout.rounded_norm,mul_add,mul_one,← mul_assoc,mesh_mul,one_mul]
  exact (norm_le_norm_sub_add _ x).trans (add_le_add
    (by rw [← dist_eq_norm]; exact Collision.rounded_dist _ _) le_rfl)

theorem point_lower (p : Site) (r : Spacing) (x : Point 2) :
    r.val*‖x‖ ≤ ‖point p r x - p‖+1 := by
  rw [point,add_sub_cancel_left]
  apply le_of_mul_le_mul_left _ (mesh r).property
  rw [← mul_assoc,mesh_mul,one_mul,mul_add,mul_one,← TreeJet.Layout.rounded_norm,add_comm _ (mesh r).val]
  exact (norm_le_norm_sub_add x _).trans (add_le_add
    (by rw [← dist_eq_norm,dist_comm]; exact Collision.rounded_dist _ _) le_rfl)

theorem point_pair (p : Site) (r : Spacing) (x y : Point 2) :
    r.val*dist x y ≤ dist (point p r x) (point p r y)+2 := by
  let a := mesh r
  let z := fun v => position a (Collision.cell a v)
  have hx : dist x (z x) ≤ a.val := (dist_comm ..).trans_le (Collision.rounded_dist ..)
  have hy : dist (z y) y ≤ a.val := Collision.rounded_dist ..
  apply le_of_mul_le_mul_left _ a.property
  rw [← mul_assoc,show a.val*r.val = 1 from mesh_mul r,one_mul,mul_add,point,point,
    dist_add_left,dist_eq_norm (Collision.cell a x) (Collision.cell a y),← TreeJet.Layout.position_dist]
  change dist x y ≤ dist (z x) (z y)+a.val*2
  linarith only [hx,hy,dist_triangle x (z x) y,dist_triangle (z x) (z y) y]

variable {m N j : ℕ} {p : Site} {R ρ τ r : Spacing} {x : Point 2}

theorem Zone.foot (h : Zone m N j p R ρ τ r) (hx : radius x ≤ 4) :
    Placed m N j (diameter ρ τ r) (point p r x) := by
  refine ⟨h.exponent,h.large,h.leg_room,?_⟩
  have he := mul_le_mul_of_nonneg_left ((Collision.norm_le_radius _).trans hx) r.property.le
  have hd := (diameter_le ρ τ r).trans (h.thin.trans (mul_le_of_le_one_left r.property.le h.unit_le))
  linarith only [norm_le_norm_sub_add (point p r x) p,point_upper p r x,he,hd,h.large_radius,h.upper]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
end
