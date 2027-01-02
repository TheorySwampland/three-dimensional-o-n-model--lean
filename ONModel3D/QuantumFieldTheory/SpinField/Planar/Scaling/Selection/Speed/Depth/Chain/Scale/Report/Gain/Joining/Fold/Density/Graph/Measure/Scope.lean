module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Lattice

/-! Separate the size and clock of the normalized diagram from the relative position of its lattice origin. The base offset and the extra physical translation can both vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Network
open QFTInfra.Foundation (Point radius)

variable {κ : Type} {F : Flow.Frame κ}

structure Scope (t₀ t' : F.Tone) (z' : Point 2) (a : ℤ) (v : Flow.Family) (B : ℝ) : Prop where
  label : t'.val.val = Flow.shrink F.ratio.val F.period F.period_pos v
  size : F.size t' ≤ B
  clock : |((Flow.period F.ratio.val F.period v + a : ℤ):ℝ)| ≤ B
  center : radius (z' + F.period^(Flow.period F.ratio.val F.period v + a) •
    Limb.origin t' - Limb.origin t₀) ≤ Real.exp B

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
