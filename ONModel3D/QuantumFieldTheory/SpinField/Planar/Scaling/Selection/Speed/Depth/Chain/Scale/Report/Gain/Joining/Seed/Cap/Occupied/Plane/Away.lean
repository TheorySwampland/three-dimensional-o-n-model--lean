module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Chart
import Mathlib.Tactic.Linarith

/-! The physical deletion pays for both separation from the inversion pole and each item’s individual guard in the projected chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow MeasureTheory Critical Spherical
open QFTInfra.Foundation (Point)
open Mark.Tree (nodes mem_nodes nodes_join)
open Letter.Period.Magnetic.Placement (Layout stack place inside_place)
open Mixed (Graph)
open Projection.Registration (Model)
open Lens (View Away)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {u b B d : ℝ} {c : Point 2}
    {w z : Network.Flow.Family} {M : Projection.Registration.Model F}
    {r U : ℝ} {v : View F c r}

def margin (F : Frame κ) (U r : ℝ) := 2*(Lens.depth F U+1)*r

theorem margin_pos (F : Frame κ) (hu : 0 < U) (hr : 0 < r) : 0 < margin F U r :=
  mul_pos (mul_pos zero_lt_two (add_pos (Lens.depth_pos F hu) one_pos)) hr

theorem distance (v : View F c r) {y : Point 2} (hy : QFTInfra.Foundation.radius y ≤ 2) :
    ‖y-c‖ ≤ 2*(dist (Atlas.chart Atlas.north y) (-v.axis) + r) := by
  have hx := Folded.hemisphere (v.center.trans one_le_two)
  have hh : (1:ℝ)/2 ≤ Real.sqrt (Atlas.unit y * Atlas.unit c) := by
    rw [← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1/2) (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_pos (Atlas.unit_pos _) (Atlas.unit_pos _)).le,pow_two]
    exact mul_le_mul (Folded.hemisphere hy) hx (by norm_num) (Atlas.unit_pos _).le
  have ht := dist_triangle (Atlas.chart Atlas.north y) (-v.axis) (Atlas.chart Atlas.north c)
  rw [Atlas.chart_dist] at ht
  refine (Collision.norm_le_radius (y-c)).trans ?_
  have h : (1:ℝ)/2 * QFTInfra.Foundation.radius (y-c) ≤
      dist (Atlas.chart Atlas.north y) (-v.axis) + r :=
    (mul_le_mul_of_nonneg_right hh (Mobius.radius_nonneg (y-c))).trans
      (ht.trans (add_le_add le_rfl v.near))
  change QFTInfra.Foundation.radius (y-c) ≤ _
  linarith only [h]

variable (hb : b < 1/2) (hp : 2*M.guard ≤ G.protect)
    (he : F.ratio.val = G.ratio.val) (ht : F.period = G.period) (x : Slot.Local G b)

include hb hp he ht in
theorem away (v : View F c r) (hu : 0 < U) (h : Clear G c (margin F U r) x.val) :
    Away v M U 2 (chart x.val) := by
  have ha (i : Fin x.val.1) :
      M.guard * (chart x.val).finalScale F.ratio.val i + Lens.depth F U * r ≤
        dist ((chart x.val).point i) (-v.axis) := by
    have hl := h i
    rw [← he,margin] at hl
    have hw := mul_le_mul_of_nonneg_right hp ((x.val.2 i).last_pos F.ratio_ge).le
    change M.guard * (Atlas.unit (x.val.2 i).center * (x.val.2 i).last F.ratio.val) + _ ≤
      dist (Atlas.chart Atlas.north (x.val.2 i).center) (-v.axis)
    linarith only [hl,hw,distance v (small hb hp x i),
      Folded.last_le (zero_le_one.trans M.guard_pos) F.ratio_ge (x.val.2 i)]
  refine ⟨full hb hp he ht x,fun i => ?_,fun i => ?_,zero_lt_two,fun i => ?_⟩
  · exact (le_add_of_nonneg_right (mul_pos (Lens.depth_pos F hu) v.pos).le).trans (ha i)
  · exact (le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans M.guard_pos)
      ((chart x.val).final_pos F.ratio_ge i).le)).trans (ha i)
  exact (dist_le_norm_add_norm _ _).trans (by rw [Graph.norm_point,norm_neg,v.norm_axis]; norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
