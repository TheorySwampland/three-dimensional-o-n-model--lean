module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Decoder

/-! A contractive projection from the assembled complex support family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Spherical.Projection (Canvas)

structure Lower {Y : Type} [Fintype Y] (d : Canvas Y)
    (Z : Finset Y → Type) [∀ j, NormedAddCommGroup (Z j)] [∀ j, NormedSpace ℂ (Z j)]
    (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] where
  map : ↥(d.space ℂ Z) →L[ℝ] W
  bound : ‖map‖ ≤ 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
