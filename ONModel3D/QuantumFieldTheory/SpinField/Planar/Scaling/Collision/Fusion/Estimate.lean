module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Assembly
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Exposure
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Patch
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Reflection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple

/-! The two-scale estimate of xy-cft/endpoint/fusion.md (3). The same
first-moment estimate applies to either order of the ordinary endpoints
on the bridge marked at the distant site. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion

open NonGaussian

theorem twoScale_at (ρ : Slope) {ν : State} (hν : IsFreeBoundaryState betaChi ν) :
    TwoScaleAt ρ ν :=
  Estimate.of_estimates_at ρ hν (Estimate.patchBound_at ρ hν) (Estimate.tripleBound_at ρ hν)
    (Estimate.exposure_at ρ hν) (Estimate.reflection hν)

theorem twoScale {ν : State} (hν : IsFreeBoundaryState betaChi ν) : TwoScale ν :=
  Estimate.of_estimates hν (Estimate.patchBound hν) (Estimate.tripleBound hν)
    (Estimate.exposure hν) (Estimate.reflection hν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion
