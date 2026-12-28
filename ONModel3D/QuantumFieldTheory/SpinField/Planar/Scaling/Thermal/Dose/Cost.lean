module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm

/-! The critical one-arm input follows from the same pinning estimate
used for conditioning on a spin wall. Only sufficiently large cubes enter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose

open MeasureTheory Filter NonGaussian
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost)

theorem oneArm_of_cost {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {C : ℝ} (hC : 0 < C)
    (hc : ∀ᶠ k in atTop, Cost betaChi (box (4*k)) (box k) (cubeWall (4*k)) C) :
    OneArm ν := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp hc
  refine ⟨(32*C)^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (5 * (K+1))] with r hr
  exact Stress.Fixed.Shell.Arm.density hν (hK (r/5) (by omega)) hC
    (by omega) (by omega) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose
