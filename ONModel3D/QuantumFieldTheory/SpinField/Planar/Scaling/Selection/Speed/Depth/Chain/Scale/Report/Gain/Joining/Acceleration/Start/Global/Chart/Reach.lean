module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Adaptive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Observable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Order
import Mathlib.Tactic.Linarith

/-! A capped chordal scale for spherical insertion, defined also on the empty graph. Its variation in the insertion point is bounded by chordal distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Mixed (Graph)
open Spherical.Atlas (Cell Space area)
open Spherical.Pressure.Convolution (inventory entry)
open MeasureTheory Metric
open scoped Classical ENNReal Topology

variable {g v : Graph} {d r : ℝ} {y z : Space}
set_option maxHeartbeats 900000

open Seed.Cap.Occupied.History (Cloud)

def reach (d : ℝ) (g : Graph) := clipped (Cloud.actual g) d

theorem reach_pos (hd : 0 < d) (g : Graph) (y : Space) : 0 < reach d g y :=
  clipped_pos hd _ _

theorem reach_le (d : ℝ) (g : Graph) (y : Space) : reach d g y ≤ d :=
  clipped_le ..

theorem reach_item (d : ℝ) (g : Graph) (y : Space) (i : Fin g.word.1) :
    reach d g y ≤ max (dist y (g.point i)) (g.initialScale i) :=
  clipped_item (Cloud.actual g) d y i

theorem reach_source (h : reach d g y < d) :
    ∃ i, reach d g y = max (dist y (g.point i)) (g.initialScale i) :=
  clipped_source h

theorem reach_lower (hr : r ≤ d)
    (hi : ∀ i, r ≤ max (dist y (g.point i)) (g.initialScale i)) :
    r ≤ reach d g y := clipped_lower hr hi

theorem adaptive_le_reach (a : Cloud) (d : ℝ) (g : Graph) (y : Space) :
    adaptive a d g y ≤ reach d g y := by
  rw [adaptive,clipped_add]
  exact min_le_left ..

theorem reach_dist (d : ℝ) (g : Graph) (y z : Space) :
    reach d g y ≤ reach d g z + dist y z := by
  refine sub_le_iff_le_add.mp (reach_lower
    ((sub_le_self _ dist_nonneg).trans (reach_le d g y)) fun i => ?_)
  have h := reach_item d g y i
  have h₁ := le_max_left (dist z (g.point i)) (g.initialScale i)
  have h₂ := le_max_right (dist z (g.point i)) (g.initialScale i)
  refine sub_le_iff_le_add.mpr (h.trans (max_le ?_ ?_))
  · linarith only [dist_triangle y z (g.point i),h₁]
  exact h₂.trans (le_add_of_nonneg_right dist_nonneg)

theorem reach_continuous (d : ℝ) (g : Graph) : Continuous (reach d g) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun y z => ?_)
  rw [NNReal.coe_one,one_mul,Real.dist_eq,abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (reach_dist d g y z),
    sub_le_iff_le_add'.mpr ((reach_dist d g z y).trans_eq (by rw [dist_comm]))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
