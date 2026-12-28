module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Screen
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Height
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Choose the common observation from the shell estimate and transfer
its cost to the critical free state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Screen

open StatisticalMechanics NonGaussian Scaling.Equator.Window

theorem free {ν : Ramp.Channel.State} (hν : IsFreeBoundaryState betaChi ν) : Uniform hν :=
  uniform hν (Block.Transfer.bound hν Current.bounded_twist)
    (Height.offer (Ramp.Shell.average_free hν))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Screen
