module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Integrability

/-! The free cube resamples every smaller window, at each coupling. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress.Fixed Stress.Fixed.Construction
open Critical StatisticalMechanics StatisticalMechanics.LayerBridge

variable {β : ℝ} {r n : ℕ}

theorem freeCube_resamples (hn : 0 < n) (hr : r ≤ n) :
    ResamplesWindow β (box r) (freeCube β n) :=
  fun F => integral_resample_of_interior _ (freeCube_interior hn hr) _ _ (observe F)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
