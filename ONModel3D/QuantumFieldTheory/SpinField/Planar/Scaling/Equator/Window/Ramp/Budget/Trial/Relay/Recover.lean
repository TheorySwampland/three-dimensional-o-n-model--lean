module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover.Repeat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing.Tests

/-! Mirror estimates for finite families suffice for the variation
of the complete conditional table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover

open StatisticalMechanics Plan.Scale

variable {ν : State} {α C : ℝ}

/-- The two inputs are the first moment for the squared Hellinger
distance and the reflected correlations of finite families. -/
theorem estimates (a : Growth ν α C) (ht : Current.BoundedTwist)
    (hs : ∃ β K : ℝ, 2 < β ∧ β < 3 ∧ 1 ≤ K ∧ Distance.SquareFirst β K)
    (hm : ∃ k : ℕ, ∃ B : ℝ, 1 ≤ k ∧ 1 ≤ B ∧ Smoothing.Spacing.Mirrors ν k B)
    (p : ℕ) (hp : Even p) (hp' : p ≠ 0) :
    ∃ A B : ℝ, Collar.Estimates ν p A B := by
  obtain ⟨k,B,hk,hB,he⟩ := hm
  refine Distance.estimates_of_first a ht hs ?_ p hp hp'
  intro b
  obtain ⟨A,hA,h⟩ := Smoothing.Spacing.tests a ht he hk hB b
  exact ⟨A, zero_le_one.trans hA, h.long a.free⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover
end
