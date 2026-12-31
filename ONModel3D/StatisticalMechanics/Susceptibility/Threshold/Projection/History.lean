module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Observable

/-! Identify the common exterior projection with the resampled vector
and its norm in the thermal bond estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection

open Synchronous QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal

variable {ν : State} (hν : IsFreeBoundaryState NonGaussian.betaChi ν)

include hν

theorem P_eq_predicted (X : Reading) (r : ℝ) :
    P ν r (vec ν X) = Bond.Single.predicted ν r X := by
  rw [P_vec (NonGaussian.Threshold.state_of_free hν).gibbs]
  exact congrArg (vec ν) (ContinuousMap.ext (predict_apply _ _ _))

theorem D_eq_DX (X : Reading) (r : ℝ) :
    D ν X r = Bond.Single.History.Moment.DX ν X r :=
  congrArg norm (P_eq_predicted hν X r)

theorem D_eq_bond (r : ℝ) :
    D ν (Unit.U ν 0) r = Bond.D ν r :=
  congrArg norm ((P_eq_predicted hν _ _).trans (Bond.Single.predicted_heat ν r))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection
end
