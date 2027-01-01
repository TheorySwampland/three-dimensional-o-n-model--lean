module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Unit.Result

/-! Decreasing the ordinary magnetic units leaves every marked chain unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Top

open Finset Network Network.Flow Network.Flow.Mark
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open scoped Classical
open Registration
open Registration.Arm (Anchor)
open Mixed (Graph)

def Bonds (w y : Family) : Prop :=
  ∃ f : Fin w.1 → Item, y = ⟨w.1,f⟩ ∧ ∀ i,
    (f i).center = (w.2 i).center ∧ (f i).marks = (w.2 i).marks ∧
    (f i).pin.2.2 = (w.2 i).pin.2.2 ∧ (f i).first ≤ (w.2 i).first ∧
    ((w.2 i).marks ≠ 0 → (f i).first = (w.2 i).first)

def factor (δ : ℝ) (w : Family) := ∏ i, (w.2 i).first^δ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Top
end
