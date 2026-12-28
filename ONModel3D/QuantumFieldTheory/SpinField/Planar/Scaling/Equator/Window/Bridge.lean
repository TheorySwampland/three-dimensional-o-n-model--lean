module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The ordinary path comparison and critical calibration are
available before selecting a subsequential magnetic limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

open MeasureTheory StatisticalMechanics Filter
open NonGaussian (betaChi)
open Ramp (Gap)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η γ : ℝ}

theorem calibrated (hν : IsFreeBoundaryState betaChi ν) :
    ∃ E C α, Calibration ν E C α :=
  calibration_of_twist hν Current.bounded_twist

theorem transit (hν : IsFreeBoundaryState betaChi ν)
    (hη : 0 < η) (hη' : η ≤ 1) (hγ : 100*γ ≤ η) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ {c : Site} {R i : ℕ} {D Λ : Finset Site}
      (g : Gap c R D), (R:ℝ)/2^i = N → 1/g.width ≤ N^γ →
      move c (box (4*R)) ⊆ Λ → Mesh.Transit ν g Λ N η k :=
  Transit.uniform hν Current.bounded_twist (Protection.projection Current.bounded_twist)
    hη hη' hγ k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
