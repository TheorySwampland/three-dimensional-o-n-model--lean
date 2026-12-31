module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small.Condition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cost
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The aligned arm input follows from bounded twist at the susceptibility endpoint. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small

open QuantumFieldTheory.SpinField

theorem endpoint_arm : Arm NonGaussian.betaChi := by
  obtain ⟨C,hC,h⟩ := Planar.Stress.Fixed.Construction.WallGate.cost_inner Planar.Current.bounded_twist
  exact Planar.Scaling.Thermal.Dose.oneArm_of_cost NonGaussian.Threshold.free_at_chi
    hC (Filter.eventually_atTop.mpr ⟨2,h⟩)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small
