module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Clipped

/-! Clip simultaneously by the actual graph and all inactive centers. Activating an additional letter takes the smaller of the previous radius and the letter radius. -/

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
variable {a b : Cloud} {s : ℝ}

def adaptive (a : Cloud) (d : ℝ) (g : Graph) :=
  clipped ((Cloud.actual g).add a) d

theorem adaptive_pos (hd : 0 < d) (a : Cloud) (g : Graph) (y : Space) :
    0 < adaptive a d g y := clipped_pos hd _ y

theorem adaptive_le (a : Cloud) (d : ℝ) (g : Graph) (y : Space) :
    adaptive a d g y ≤ d := clipped_le ..

theorem adaptive_item (a : Cloud) (d : ℝ) (g : Graph) (y : Space) (i : Fin g.word.1) :
    adaptive a d g y ≤ max (dist y (g.point i)) (g.initialScale i) :=
  clipped_item ((Cloud.actual g).add a) d y (.inl i)

theorem adaptive_contains (h : a.Contains z s) (d : ℝ) (g : Graph) (y : Space) :
    adaptive a d g y ≤ max (dist y z) s :=
  clipped_contains (h.second (Cloud.actual g)) d y

theorem adaptive_side (h : a.Contains z s) (d : ℝ) (g : Graph) (y : Space) :
    adaptive a d g y ≤ dist y z + s := by
  have hs : 0 < s := by
    obtain ⟨i,_,hi⟩ := h
    exact (a.pos i).trans_le hi
  exact (adaptive_contains h d g y).trans (max_le
    (le_add_of_nonneg_right hs.le) (le_add_of_nonneg_left dist_nonneg))

open Spherical.Projection.Registration (position pool_initial pool_point)
open Spherical.Projection.Registration.Patch (pair)
theorem adaptive_append (a : Cloud) (d : ℝ) (g v : Graph) (y : Space) :
    adaptive a d (Registration.Patch.union g v) y =
      min (adaptive a d g y) (clipped (Cloud.actual v) d y) := by
  have hh : clipped (Cloud.actual (Registration.Patch.union g v)) d y =
      min (clipped (Cloud.actual g) d y) (clipped (Cloud.actual v) d y) := by
    refine le_antisymm (le_min (clipped_lower (clipped_le ..) ?_)
      (clipped_lower (clipped_le ..) ?_)) (clipped_lower
        ((min_le_left ..).trans (clipped_le ..)) ?_)
    · intro i
      exact clipped_contains ⟨position (pair g v) ⟨false,i⟩,pool_point ..,(pool_initial ..).le⟩ d y
    · intro i
      exact clipped_contains ⟨position (pair g v) ⟨true,i⟩,pool_point ..,(pool_initial ..).le⟩ d y
    intro i
    obtain ⟨⟨t,i⟩,rfl⟩ := (position (pair g v)).surjective i
    have hp := pool_point (pair g v) t i
    have hs := pool_initial (pair g v) t i
    change _ ≤ max (dist y ((Registration.pool (pair g v)).point
      (position (pair g v) ⟨t,i⟩))) ((Registration.pool (pair g v)).initialScale
        (position (pair g v) ⟨t,i⟩))
    rw [hp,hs]
    cases t
    · exact (min_le_left ..).trans (clipped_item (Cloud.actual g) d y i)
    exact (min_le_right ..).trans (clipped_item (Cloud.actual v) d y i)
  rw [adaptive,adaptive,clipped_add,clipped_add,hh,min_right_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
