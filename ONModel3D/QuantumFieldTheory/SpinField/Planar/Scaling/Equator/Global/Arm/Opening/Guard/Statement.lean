module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Narrow

/-! # The three parts of the bound for the narrow column

Two classical readings separate the column from the far sites. What is
left are the entropies of two thin islands inside the measured layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open MeasureTheory Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Plane (layer sample record)
open Prior (flat)

/-- A vertical column in a frame, of half-width w and half-height two
in units of r. -/
def Column (w r : ℝ) : Set ℂ := {z | |z.re| ≤ w*r ∧ |z.im| ≤ 2*r}

/-- Two classical readings on nested collars. The first is measured inside
the larger island W and the second one outside. -/
def Readings : Prop := ∀ (n : ℕ) (Z P Q C D W : Finset Sweep.Site), Z ⊆ layer n →
  P ⊆ W → C ⊆ W → W ⊆ layer n \ Z → D ⊆ layer n \ Z → Q ⊆ layer n \ Z →
  Disjoint P C → Disjoint W D → Disjoint W Q → Disjoint D Q →
    info (record n) Z P Q ≤ Prior.cmi (sample n) (flat Z) (flat C) (flat D) +
      2 * record n (Z ∪ C) P + record n (Z ∪ D) W

/-- A thin set of unmeasured sites has small averaged entropy when all other
sites up to a fixed fraction of the scale are measured. -/
def Island : Prop := ∀ s δ : ℝ, 0 < s → 0 < δ → ∃ w : ℝ, 0 < w ∧ ∀ᶠ r : ℝ in atTop,
  ∀ ω : Circle × ℂ, ω.2 ∈ cell → ∀ᶠ n in atTop, ∀ M X : Finset Sweep.Site,
    M ⊆ layer n → X ⊆ layer n \ M → (∀ i ∈ X, position ω i ∈ Column w r) →
    (∀ i ∈ layer n, ∀ j ∈ X, ‖position ω i - position ω j‖ ≤ s*r → i ∈ M ∪ X) →
      record n M X ≤ δ

/-- After the two caps are read outside the column, the angles near the column
have small classical information about all angles at a fixed distance. -/
def Tube : Prop := ∀ a s δ : ℝ, 0 < a → a ≤ 1/8 → 0 < s → 0 < δ → ∃ w : ℝ, 0 < w ∧
  ∀ᶠ r : ℝ in atTop, ∀ ω : Circle × ℂ, ω.2 ∈ cell → ∀ᶠ n in atTop, ∀ e : ℝ, 0 < e → e ≤ w →
    ∀ C D : Finset Sweep.Site,
      C ⊆ layer n \ sites ω (prior r a e) → D ⊆ layer n \ sites ω (prior r a e) →
      (∀ i ∈ C, position ω i ∈ Column w r) →
      (∀ i ∈ C, ∀ j ∈ D, s*r ≤ ‖position ω i - position ω j‖) →
        Prior.cmi (sample n) (flat (sites ω (prior r a e))) (flat C) (flat D) ≤ δ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
end
