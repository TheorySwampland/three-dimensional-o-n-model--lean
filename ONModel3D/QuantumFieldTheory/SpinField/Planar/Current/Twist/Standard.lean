module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Scan

/-! The standard cylinder uses just one critical record slope.
The same free state supplies the two-charge growth bound and the
single-root estimate in the magnetic pressure comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist

open NonGaussian
open IntegerCharge.Growth.History (State)
open Row.Aperture (MarkedTests)
open Row.Region.Suffix (Bound Time logPrice relative)
open Scaling.Thermal.Length (X)
open Scaling.Thermal.Length.Marked.Series (indices)
open StatisticalMechanics.PhaseDiagram.XY (freeState)

theorem bounded_of_contact {ν : State} (hν : IsFreeBoundaryState betaChi ν)
    (hs : Row.SingleRoot ν) (hb : Scaling.Record.Contact.Bounds ν) : BoundedTwist := by
  obtain ⟨δ,A,hδ,hA,hy⟩ := hb.charge
  exact bounded_of_regular hν hδ hA (fun j => hy (2^j)) hs

/-- Fix the record slope independently of the two marked tests. -/
theorem standard_criterion :
    ∃ α : ℝ, 0 < α ∧ α < 1/12 ∧ (Bound 4 α →
      MarkedTests (freeState betaChi) → BoundedTwist) := by
  obtain ⟨α,hα,hα',hs⟩ := Row.Aperture.bounds (le_refl 4)
  refine ⟨α,hα,hα',fun hb ht => ?_⟩
  obtain ⟨hr,hc⟩ := hs hb _ Threshold.free_at_chi ht
  exact bounded_of_contact Threshold.free_at_chi hr hc

/-- It suffices to verify the three-scale time comparison for this
one slope and the two marked estimates on flat contact sequences. -/
theorem time_criterion :
    ∃ α : ℝ, 0 < α ∧ α < 1/12 ∧
      ((∀ ε > (0:ℝ), ∃ r ≥ 4, ∃ B ≥ 1, ∃ b,
        Time (logPrice r) relative (indices (Budget.dyadicLog (X betaChi)) (1+α)) ε B b) →
        MarkedTests (freeState betaChi) → BoundedTwist) := by
  obtain ⟨α,hα,hα',hs⟩ := standard_criterion
  exact ⟨α,hα,hα',fun ht => hs (Row.Region.Scan.bound le_rfl hα hα' ht)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist
