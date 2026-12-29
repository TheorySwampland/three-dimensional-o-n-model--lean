module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Prefix.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Unit

/-! The critical arm bound is independent of the averaging scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open Filter MeasureTheory Real Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open scoped Topology
open StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)

open Window.Pulse

namespace Prefix

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α : ℝ}

theorem arm_bound (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α : ℝ, 0 < α → ∀ t,
      smooth α (Tube.arm (entropy ν) 1) t ≤ C := by
  obtain ⟨C,hC,hc⟩ := Contact.unit hν
  exact ⟨C,hC,fun _ ha => smooth_bound_of hν ha hc⟩

theorem charge (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p t : ℝ, smooth α (Tube.arm (entropy ν) 1) t ≤
      C * (1 + smooth α (Solo.signal (entropy ν) (Solo.q p 1)) t) := by
  obtain ⟨C,hC,hc⟩ := Contact.unit hν
  exact ⟨C,hC,charge_of hν ha hC hc⟩

end Prefix

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
