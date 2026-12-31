module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step.Limit
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Leg.Scale
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Identity

/-! Separated lattice estimates for the four kernels. The scalar insertion
only needs prediction moments. Its difference follows by translating
the complete product and differencing the two magnetic legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step

open PhaseDiagram Determinant
open Synchronous (Reading)
open QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal

variable {β : ℝ} {F : ℕ → Frame} {R d : ℕ → ℕ} {X : ℕ → Reading}

theorem of_moments (hν : Detect.Row β (XY.freeState β)) (ha : AxialPower β)
    (hs : Scale β F R) (hx : Determinant.Shifted F R d X)
    (he : Drift β F R) (hp : Predictable β R X) : Regular.Step β F R :=
  of_legs hν hs hx he hp fun J hJ p hq => Moment.Leg.scale_at hν ha hs J hJ p hq 2

theorem at_chi (hs : Scale NonGaussian.betaChi F R) (hx : Determinant.Shifted F R d X)
    (he : Drift NonGaussian.betaChi F R) (hp : Predictable NonGaussian.betaChi R X) :
    Regular.Step NonGaussian.betaChi F R :=
  of_moments Moment.Leg.critical axial_power hs hx he hp

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step
end
