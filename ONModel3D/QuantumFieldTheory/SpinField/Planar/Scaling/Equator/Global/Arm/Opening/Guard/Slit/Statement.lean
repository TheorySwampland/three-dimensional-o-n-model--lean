module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Scale

/-! # Two separated sets after a record that is almost complete

The record misses few sites of the layer in a large cube. The set U lies
in the layer, while the far spins V can be anywhere in space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open MeasureTheory Filter
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)

/-- A bounded planar set is almost independent of separated spins after a
dense planar record. -/
def Dense (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ K s ε : ℝ, 0 < s → 0 < ε → ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ᶠ r : ℝ in atTop,
    ∀ J U V : Finset Site, Flat J → Flat U → ((missing J 0 ⌈N*r⌉₊).card : ℝ) ≤ η * r^2 →
      (∀ x ∈ U, ‖x‖ ≤ K*r) → (∀ x ∈ U, ∀ y ∈ V, s*r ≤ ‖x - y‖) → Layer.cmi ν J U V ≤ ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
end
