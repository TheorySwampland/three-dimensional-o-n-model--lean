module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale.Estimate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Record

/-! All positive even moments for the recovery of the actual table.
Both the first Hellinger moment and the estimate for the two endpoint
records are evaluated on finite free volumes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror

open MeasureTheory StatisticalMechanics
open Plan.Scale (State Growth)

theorem estimates {ν : State} {α C K H : ℝ}
    (a : Growth ν α C) (ht : Current.BoundedTwist)
    (hk : 1 ≤ K) (hH : 0 ≤ H)
    (h₁ : ∀ (o : Site) (l d : ℕ), 1 ≤ l → l ≤ d → Relay.FirstRate ν o l d K)
    (h₂ : ∀ (o : Site) (l d : ℕ), 1 ≤ l → l ≤ d → Relay.SecondRate ν o l d H)
    (p : ℕ) (hp : Even p) (hp' : p ≠ 0) :
    ∃ A B : ℝ, Relay.Collar.Estimates ν p A B :=
  Scale.estimates_of_records a ht hk hH h₁ h₂ (Affinity.first ht) (Record.records ν) p hp hp'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror
