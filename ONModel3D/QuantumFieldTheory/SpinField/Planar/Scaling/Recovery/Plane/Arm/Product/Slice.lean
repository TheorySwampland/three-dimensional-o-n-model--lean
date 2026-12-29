module

public import Mathlib.MeasureTheory.Measure.Prod

/-! The rectangle identity forces two sections with overlap to agree almost everywhere. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open Filter MeasureTheory

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
variable {μ : Measure A} {ν : Measure B} {S : Set (A × B)}

theorem slices (_hS : MeasurableSet S)
    (h : ∀ᵐ b ∂ν, ∀ᵐ b' ∂ν, ∀ᵐ a ∂μ, ∀ᵐ a' ∂μ,
      (a,b) ∈ S → (a',b') ∈ S → ((a',b) ∈ S ↔ (a,b') ∈ S)) :
    ∀ᵐ b ∂ν, ∀ᵐ b' ∂ν,
      (∀ᵐ a ∂μ, (a,b) ∈ S ↔ (a,b') ∈ S) ∨
      (∀ᵐ a ∂μ, ¬ ((a,b) ∈ S ∧ (a,b') ∈ S)) := by
  classical
  filter_upwards [h] with b hb
  filter_upwards [hb] with b' hb'
  by_cases hsep : ∀ᵐ a ∂μ, ¬ ((a,b) ∈ S ∧ (a,b') ∈ S)
  · exact Or.inr hsep
  · left
    have hf : ∃ᶠ a in ae μ, (a,b) ∈ S ∧ (a,b') ∈ S := by
      simpa only [not_not] using (not_eventually.mp hsep)
    obtain ⟨a, ha, ha'⟩ := (hf.and_eventually hb').exists
    filter_upwards [hb', ha'] with x hx hax
    constructor
    · intro hx₁
      by_contra hx₂
      exact hsep (hx.mono fun y hxy hy => hx₂ ((hxy hx₁ hy.2).mp hy.1))
    · intro hx₂
      exact (hax ha.1 hx₂).mpr ha.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
