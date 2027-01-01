module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Distance
import Mathlib.Tactic.Linarith

/-! The actual sensor fields are separated from one another and from
the current wall. Both sides of the current template lie inside the
next annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open Critical Reference Finset
open QFTInfra.Foundation (Point radius)

def field (m N j : ℕ) (p : Site) (ρ τ r : Spacing) (x : Point 2) :=
  TreeJet.Layout.outer m (j^N) (diameter ρ τ r) (point p r x)

namespace Zone

variable {m N j : ℕ} {p z : Site} {R ρ τ r r' : Spacing} {x y : Point 2}
    (h : Zone m N j p R ρ τ r)

include h

theorem distance (hz : z ∈ field m N j p ρ τ r x) :
    ‖z-p‖ ≤ ρ.val*r.val/2 + (1+r.val*‖x‖) := by
  have hd := (diameter_le ρ τ r).trans h.thin
  exact (norm_sub_le_norm_sub_add_norm_sub z (point p r x) p).trans
    (add_le_add ((h.leg_room.limit hz).trans (by linarith only [hd])) (point_upper ..))

theorem inside (hx : radius x ≤ R.val/16) :
    field m N j p ρ τ r x ⊆ TreeJet.Layout.inner m (j^N) (height R r) p := by
  intro z hz
  have he := mul_le_mul_of_nonneg_left ((Collision.norm_le_radius _).trans hx) r.property.le
  exact h.placed.room.within ((h.distance hz).trans (by
    linarith only [he,h.ample,h.thick,le_height R r]))

theorem outside (hx : 1 < radius x) :
    Disjoint (field m N j p ρ τ r x) (TreeJet.Layout.outer m (j^N) (height R r) p) := by
  refine disjoint_left.mpr fun z hz ht => ?_
  have hn : 1 < 2*‖x‖ := hx.trans_le (Collision.Ring.radius_le_two_norm x)
  have hl := mul_lt_mul_of_pos_left hn r.property
  have he := norm_sub_le_norm_sub_add_norm_sub (point p r x) z p
  rw [norm_sub_rev (point p r x) z] at he
  linarith only [he,hl,point_lower p r x,h.leg_room.limit hz,h.placed.room.limit ht,
    (diameter_le ρ τ r).trans h.thin,height_le R r,h.ample,h.thick,
    mul_le_mul_of_nonneg_right h.small r.property.le]

theorem apart (hxy : 4*ρ.val < radius (x-y)) :
    Disjoint (field m N j p ρ τ r x) (field m N j p ρ τ r y) := by
  refine disjoint_left.mpr fun z hx hy => ?_
  have hn : 4*ρ.val < 2*dist x y := by
    rw [dist_eq_norm]
    exact hxy.trans_le (Collision.Ring.radius_le_two_norm _)
  have he := norm_sub_le_norm_sub_add_norm_sub (point p r x) z (point p r y)
  rw [norm_sub_rev (point p r x) z,← dist_eq_norm (point p r x) (point p r y)] at he
  linarith only [he,h.leg_room.limit hx,h.leg_room.limit hy,point_pair p r x y,
    (diameter_le ρ τ r).trans h.thin,h.ample,mul_lt_mul_of_pos_left hn r.property]

theorem advance (h' : Zone m N j p R ρ τ r') (hr : 64*r.val ≤ R.val*r'.val)
    (hx : radius x ≤ 4) :
    field m N j p ρ τ r x ⊆ TreeJet.Layout.inner m (j^N) (height R r') p := by
  intro z hz
  have he := mul_le_mul_of_nonneg_left ((Collision.norm_le_radius _).trans hx) r.property.le
  exact h'.placed.room.within ((h.distance hz).trans (by
    linarith only [he,hr,h.large_radius,le_height R r',mul_le_of_le_one_left r.property.le h.unit_le]))

end Zone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
end
