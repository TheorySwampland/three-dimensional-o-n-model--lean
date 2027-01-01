module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Gauge.Result

/-! The display threshold in the traced construction also supplies the
interior comparison and both potential identities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open MeasureTheory NonGaussian
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε δ : ℝ}

theorem uniform (hν : IsFreeBoundaryState betaChi ν)
    (had : Bridge.TracedAdmits ν ε δ) : Uniform ν δ :=
  ⟨had.strong.admits.1,stable hν (had.separation hν),
    Potential.screen hν (had.separation hν),Potential.gauge hν (had.separation hν)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
