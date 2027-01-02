module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Cloud
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Order

/-! Include every occupied or auxiliary center in the available radius before deciding which letter to activate. An empty family has the clipping radius itself. -/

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

def clipped (a : Cloud) (d : ℝ) (y : Space) : ℝ :=
  if Nonempty a.I then min d (Atlas.Gap.reach a.point a.height y) else d

theorem clipped_measurable (a : Cloud) (d : ℝ) : Measurable (clipped a d) := by
  unfold clipped
  by_cases h : Nonempty a.I
  · simp only [ite_eq_left h]
    exact measurable_const.min Atlas.Gap.reach_measurable
  simp only [ite_eq_right h]
  exact measurable_const

theorem clipped_pos (hd : 0 < d) (a : Cloud) (y : Space) : 0 < clipped a d y := by
  unfold clipped
  split
  · exact lt_min hd (Atlas.Gap.reach_pos a.pos a.point y)
  exact hd

theorem clipped_le (a : Cloud) (d : ℝ) (y : Space) : clipped a d y ≤ d := by
  unfold clipped
  split
  · exact min_le_left _ _
  exact le_rfl

theorem clipped_item (a : Cloud) (d : ℝ) (y : Space) (i : a.I) :
    clipped a d y ≤ max (dist y (a.point i)) (a.height i) := by
  rw [clipped,ite_eq_left (show Nonempty a.I from ⟨i⟩)]
  exact (min_le_right _ _).trans (ciInf_le (Set.finite_range _).bddBelow i)

theorem clipped_source (h : clipped a d y < d) :
    ∃ i, clipped a d y = max (dist y (a.point i)) (a.height i) := by
  by_cases hv : Nonempty a.I
  · rw [clipped,ite_eq_left hv] at h ⊢
    rw [min_eq_right (le_of_not_ge fun hh => h.ne (min_eq_left hh))]
    exact Atlas.Gap.reach_attained ..
  simp only [clipped,ite_eq_right hv,lt_self_iff_false] at h

theorem clipped_lower (hr : r ≤ d)
    (hi : ∀ i, r ≤ max (dist y (a.point i)) (a.height i)) :
    r ≤ clipped a d y := by
  rcases (clipped_le a d y).eq_or_lt with h | h
  · exact hr.trans_eq h.symm
  obtain ⟨i,he⟩ := clipped_source h
  exact (hi i).trans_eq he.symm

theorem clipped_contains (ha : a.Contains z s) (d : ℝ) (y : Space) :
    clipped a d y ≤ max (dist y z) s := by
  obtain ⟨i,rfl,hi⟩ := ha
  exact (clipped_item a d y i).trans (max_le_max le_rfl hi)

theorem clipped_add (a b : Cloud) (d : ℝ) (y : Space) :
    clipped (a.add b) d y = min (clipped a d y) (clipped b d y) := by
  refine le_antisymm (le_min (clipped_lower (clipped_le ..) ?_)
    (clipped_lower (clipped_le ..) ?_)) (clipped_lower
      ((min_le_left ..).trans (clipped_le ..)) ?_)
  · exact fun i => clipped_contains ((a.member i).first b) d y
  · exact fun i => clipped_contains ((b.member i).second a) d y
  rintro (i|i)
  · exact (min_le_left ..).trans (clipped_item a d y i)
  exact (min_le_right ..).trans (clipped_item b d y i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
