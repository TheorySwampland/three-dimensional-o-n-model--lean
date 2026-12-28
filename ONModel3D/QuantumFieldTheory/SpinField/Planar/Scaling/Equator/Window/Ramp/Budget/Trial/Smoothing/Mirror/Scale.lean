module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale.Finite
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Mirror

/-! From the two harmonic rates to the sum of mirror norms, using rotation
and the record bound before passing to the free state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale

open MeasureTheory StatisticalMechanics
open Plan.Scale (State Growth)

theorem mirrors {ν : State} {α C K H : ℝ}
    (a : Growth ν α C) (ht : Current.BoundedTwist)
    (hk : 1 ≤ K) (hH : 0 ≤ H)
    (h₁ : ∀ (o : Site) (l d : ℕ), 1 ≤ l → l ≤ d → Relay.FirstRate ν o l d K)
    (h₂ : ∀ (o : Site) (l d : ℕ), 1 ≤ l → l ≤ d → Relay.SecondRate ν o l d H)
    (hR : RotationBound) (hw : ∃ M A : ℝ, 1 ≤ M ∧ 1 ≤ A ∧ Records ν M A) :
    ∃ k : ℕ, ∃ B : ℝ, 1 ≤ k ∧ 1 ≤ B ∧ Spacing.Mirrors ν k B := by
  obtain ⟨M,A,hM,hA,h⟩ := hw
  exact Relay.Mirror.mirrors a (finite a ht hk hH h₁ h₂ hR hM hA h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale
