module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Frame

/-! # The column in the infinite free state

All sets are finite and the bounds are uniform in the frame. The record
lies in the layer, while the far spins can be anywhere in space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open MeasureTheory Filter
open UniqueCFT.Entropy.Sweep
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)

variable (ν : ProbabilityMeasure (SpinConfiguration 2))

/-- Without a record a thin column is almost independent of the far spins. -/
def Thin : Prop := ∀ s ε : ℝ, 0 < s → 0 < ε → ∃ w : ℝ, 0 < w ∧ ∀ᶠ r : ℝ in atTop,
  ∀ ω : Circle × ℂ, ω.2 ∈ cell → ∀ P Q : Finset Site, Flat P →
    (∀ x ∈ P, spot ω x ∈ Column w r) → (∀ x ∈ P, ∀ y ∈ Q, s*r ≤ ‖x - y‖) →
      Layer.cmi ν ∅ P Q ≤ ε

/-- The same after a record that contains all sites of the layer near P
outside the column. -/
def Slit : Prop := ∀ s ε : ℝ, 0 < s → 0 < ε → ∃ w : ℝ, 0 < w ∧ ∀ᶠ r : ℝ in atTop,
  ∀ ω : Circle × ℂ, ω.2 ∈ cell → ∀ J P Q : Finset Site, Flat J → Flat P →
    (∀ x ∈ P, spot ω x ∈ Column w r) →
    (∀ x : Site, x 0 = 0 → ∀ y ∈ P, ‖x - y‖ ≤ s*r → x ∈ J ∨ spot ω x ∈ Column w r) →
    (∀ x ∈ P, ∀ y ∈ Q, s*r ≤ ‖x - y‖) → Layer.cmi ν J P Q ≤ ε

/-- The same after a part of the two caps that is complete near P. -/
def Caps : Prop := ∀ a s ε : ℝ, 0 < a → a ≤ 1/8 → 0 < s → 0 < ε → ∃ w : ℝ, 0 < w ∧
  ∀ᶠ r : ℝ in atTop, ∀ ω : Circle × ℂ, ω.2 ∈ cell → ∀ e : ℝ, 0 < e → e ≤ w →
    ∀ J P Q : Finset Site, Flat J → Flat P → (∀ x ∈ J, spot ω x ∈ prior r a e) →
      (∀ x ∈ P, spot ω x ∈ Column w r) →
      (∀ x : Site, x 0 = 0 → ∀ y ∈ P, ‖x - y‖ ≤ s*r → spot ω x ∈ prior r a e → x ∈ J) →
      (∀ x ∈ P, ∀ y ∈ Q, s*r ≤ ‖x - y‖) → Layer.cmi ν J P Q ≤ ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
end
