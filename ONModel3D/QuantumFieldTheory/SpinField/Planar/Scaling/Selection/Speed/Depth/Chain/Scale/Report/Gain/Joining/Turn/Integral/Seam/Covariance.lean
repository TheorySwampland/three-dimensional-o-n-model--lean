module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Sphere.Halo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Exterior

/-! The two endpoint responses, the physical density and the dual are tested at one ordinary value of the table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam

open Network Network.Flow
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Calibration.Symmetry
open Calibration.Parent.Seed.Kernel (PairInvariant)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {T : Tuning κ} {o : F.Tables} {d : ℕ}
    {M : Motor F T d o} {W : Flow.Family → ℝ}

structure Covariance (M : Motor F T d o) (W : Flow.Family → ℝ) : Prop where
  fit : Fit F
  placement : Slot.Placement F (1/3)
  spacious : Room.Spacious F T F.bound
  invariant : Place.Invariant F W
  turns : Cube.Preserves F W
  near : Rigid.Near M W
  far : Rigid.Far M W
  density : Sphere.Respects T M.density W
  dual : PairInvariant F (M.link'.form W)

namespace Covariance

variable (H : Covariance M W)
include H

theorem ample : Room.Ample F T F.bound := H.spacious.ample

theorem value (R : Rigid) {w v : Flow.Family} (hw : Room.Proper F w) (hv : Room.Proper F v)
    (he : (nodes w).image R.item = nodes v) : W w = polarity R.turn.2 w * W v := by
  rw [H.turns R.turn w hw.legal hw.tuned]
  refine congrArg (_ * ·) (H.invariant (R.offset,⟨1,one_pos⟩) _ _
    ⟨Cube.legal _ hw.legal,Cube.tuned _ hw.tuned⟩ ⟨hv.legal,hv.tuned⟩ ?_)
  rw [Cube.nodes,Rigid.shift_unit,Finset.image_image]
  exact he

end Covariance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
