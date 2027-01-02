module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Extend
import Mathlib.Tactic.NormNum

/-! The native gap integral at full diameter costs its original planar integral and a single finite cap-independent tail. -/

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

def tail := Pressure.Convolution.allowance (1/16) 2

theorem gap_tail (g : Graph) : g.gap 2 ≤ g.gap (1/16) + tail :=
  Pressure.Convolution.compare (by norm_num) _ g

theorem gap_chart (hx : ∀ i, QFTInfra.Foundation.radius (w.2 i).center ≤ 2) :
    (chart w).gap 2 ≤ 32^3 * gaps w.2 2 + tail := by
  refine (gap_tail _).trans (add_le_add ?_ le_rfl)
  let p := fun i => (w.2 i).center
  let a := fun i => (w.2 i).first
  have hu (i) : 1/8 ≤ Atlas.unit (p i) :=
    (by norm_num : (1:ℝ)/8 ≤ 1/2).trans (Folded.hemisphere (hx i))
  have h := Projection.Footprint.gap Atlas.north_norm hu
    (a := a) (fun i => (w.2 i).first_pos) (by norm_num : (0:ℝ) ≤ 1/16)
    (by norm_num : (1:ℝ)/16 ≤ 1/8)
  rw [show 32*((1:ℝ)/16) = 2 by norm_num] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
