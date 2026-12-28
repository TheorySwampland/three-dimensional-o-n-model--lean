module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Rotation

/-! The first Hellinger moment and the covariance estimate for finite records
suffice for the two required estimates at every positive even order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale

open MeasureTheory StatisticalMechanics
open Plan.Scale (State Growth)

theorem estimates_of_records {ν : State} {α C K H : ℝ}
    (a : Growth ν α C) (ht : Current.BoundedTwist)
    (hk : 1 ≤ K) (hH : 0 ≤ H)
    (h₁ : ∀ (o : Site) (l d : ℕ), 1 ≤ l → l ≤ d → Relay.FirstRate ν o l d K)
    (h₂ : ∀ (o : Site) (l d : ℕ), 1 ≤ l → l ≤ d → Relay.SecondRate ν o l d H)
    (hs : ∃ β D : ℝ, 2 < β ∧ β < 3 ∧ 1 ≤ D ∧ Relay.Distance.SquareFirst β D)
    (hw : ∃ M A : ℝ, 1 ≤ M ∧ 1 ≤ A ∧ Records ν M A)
    (p : ℕ) (hp : Even p) (hp' : p ≠ 0) :
    ∃ A B : ℝ, Relay.Collar.Estimates ν p A B :=
  Relay.Recover.estimates a ht hs (mirrors a ht hk hH h₁ h₂ Rotation.bound hw) p hp hp'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale
end
