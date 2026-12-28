module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The aligned double-charge estimate at two arbitrary points
of one inner box, with the actual critical harmonic in the denominator. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread

open StatisticalMechanics PhaseDiagram Filter
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Threshold (betaChi_pos axial axial_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Thermal.Exclusion.Wall.Response.Vector (outside)
open Thermal.Length.Arrival (four four_nonneg place place_eq)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot)
open Plan.Scale

variable {ν : State} {α C : ℝ}

theorem uniform (h : Growth ν α C) :
    ∃ A : ℝ, 0 < A ∧ ∀ d : ℕ, 1 ≤ d → ∀ᶠ N : ℕ in atTop,
      ∀ s : ℕ, 1 ≤ s → 100*s ≤ d → ∀ x y : ↥(box N), x.val ∈ box s → y.val ∈ box s →
        four (identify (freeGraph betaChi_pos.le (box N)) (oneRoot (outside (d+1) N)))
          none none (some x) (some y) 1 ≤ A * axial ν s * (amplitude ν d / amplitude ν s) :=
  of_double h Current.bounded_twist (Double.uniform h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread
