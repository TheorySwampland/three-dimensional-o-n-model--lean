module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Chosen.Width

/-! The transported table and its template have the same ratio. Hence the weak budget can be quoted on the template before the transport itself is selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Network Network.Flow
open Letter.Period.Magnetic
variable {κ : Type} (F : Frame κ) (b η : Wide) (σ : ℝ)

theorem loss_same {ι : Type} (G : Frame ι) (h : G.ratio.val = F.ratio.val) (c : ℝ) :
    Placement.loss G c = Placement.loss F c := by
  rw [Placement.loss,Placement.loss,h]

theorem preWidth_same {ι : Type} (G : Frame ι) (h : G.ratio.val = F.ratio.val) :
    preWidth G b η σ = preWidth F b η σ := by
  rw [preWidth,preWidth,loss_same F G h]

theorem preWeak_same {ι : Type} (G : Frame ι) (h : G.ratio.val = F.ratio.val) :
    preWeak G b η σ = preWeak F b η σ := by
  rw [preWeak,preWeak,preWidth_same F b η σ G h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
