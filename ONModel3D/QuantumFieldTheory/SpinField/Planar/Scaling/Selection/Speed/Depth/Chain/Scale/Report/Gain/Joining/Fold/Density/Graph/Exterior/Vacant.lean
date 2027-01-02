module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shell.Tally
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Ladder

/-! The vacuum input is read on the actual empty unit sphere. No estimate for a movable hull is needed for this part of the kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Network
open Network.Flow (Frame Weight)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

def vacant (F : Frame κ) (o : F.Tables) :
    F.Quantity o (Fin F.ends.count × ℕ) :=
  Shell.term (F.read o (fun p : Fin F.ends.count × ℕ =>
    F.vacantChain p.1 p.2) .of_discrete) Weight.one (F.flat o) rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
