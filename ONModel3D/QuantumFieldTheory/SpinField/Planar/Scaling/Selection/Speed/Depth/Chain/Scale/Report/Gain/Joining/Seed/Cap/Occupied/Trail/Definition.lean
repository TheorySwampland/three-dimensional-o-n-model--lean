module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Trail.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Stop

/-! Place the actual terminal constants before choosing the calibration experiment or the number of visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Trail

open Network Network.Flow Spherical
open Spherical.Atlas.Gap (outerCost)
open Occupied.History (Cloud)
open Real (exp)
variable {κ : Type} {F : Frame κ}

def limit (M : Spherical.Projection.Registration.Model F) := (1+M.radius)⁻¹

def startPrice (F : Frame κ) (ζ V : ℝ) :=
  exp (ζ*(1 + gapRate F.ratio.val * (outerCost*V)))

def endCost (M : Spherical.Projection.Registration.Model F) (K ζ V : ℝ) :=
  K * (Cloud.final F ζ (limit M) * startPrice F ζ V)^2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Trail
end
