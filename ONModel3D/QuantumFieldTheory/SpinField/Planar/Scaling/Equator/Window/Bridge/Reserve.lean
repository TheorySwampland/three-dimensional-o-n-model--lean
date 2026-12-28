module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Prepare
import Mathlib.Tactic.Linarith

/-! Every admissible reserve supports every requested transit order
at the same critical free state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan

open NonGaussian (betaChi)
open Scale

theorem Reserve.uniform {α : ℝ} {J : ℕ} {ν : State}
    (a : Reserve α J) (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) :
    a.transits ν k :=
  Bridge.transit hν a.time (by linarith only [a.distance,a.small]) a.transit k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan
