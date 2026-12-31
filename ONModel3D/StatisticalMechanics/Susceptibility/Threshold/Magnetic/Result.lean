module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Mirror
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Approximation.Result
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Induction.Result
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Motion.Result
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Pair
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Polynomial.Result
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Reduction
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Terminal.Result

/-! Starting with the spin-odd estimate, obtain the extra ratio of
radii for a reading that is also odd under a spatial reflection. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic

open QuantumFieldTheory.SpinField
open Planar.Scaling

variable {β : ℝ} {ν : Direction.Law} [NonGaussian.IsBoundaryPhase β]

theorem mirror (hν : Thermal.Detect.Row β ν) (ha : Determinant.AxialPower β)
    (hm : Thermal.m β = 0) (ho : Direction.MirrorPower β ν false) :
    Direction.MirrorPower β ν true := by
  have hp := pairDetection hν (motion hν ha ho) (terminal hν ha (ho.wall hν ha))
  exact (resolves_of_spread hν ha (spread hν hm) (detection hν hp)).mirror hν ha

theorem wall (hν : Thermal.Detect.Row β ν) (ha : Determinant.AxialPower β)
    (hm : Thermal.m β = 0) (ho : Direction.MirrorPower β ν false) :
    ∀ b, Direction.WallPower β ν b
  | false => ho.wall hν ha
  | true => (mirror hν ha hm ho).wall hν ha

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic
