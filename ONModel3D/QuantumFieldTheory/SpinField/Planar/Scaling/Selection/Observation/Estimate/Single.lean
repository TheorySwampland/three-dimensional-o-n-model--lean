module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Rate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair

/-! In the critical free state, one real coefficient works for both
colours, every exterior radius and every bounded measurable spectator.
The error is measured in units of the inner free-box prediction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single

open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Trial
open NonGaussian (betaChi)

variable {ν : State} {α C : ℝ}

theorem prediction_bound (a : Growth ν α C) :
    ∃ M : ℝ, 0 < M ∧ Uniform ν α M := by
  obtain ⟨H,hH,hh⟩ := Wired.Pair.uniform a
  exact prediction_of_second a hH (hh 0)

theorem bound (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C κ : ℝ, 1 ≤ C ∧ 0 < κ ∧ Bound ν C κ := by
  obtain ⟨H,hH,hh⟩ := Wired.Pair.free hν
  exact of_second hν hH (hh 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single
