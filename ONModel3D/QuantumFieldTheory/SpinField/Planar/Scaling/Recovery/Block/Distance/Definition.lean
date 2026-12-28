module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Finite.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Local
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! # Prediction between two separated sequences of spin sets

The physical sets may vary with the mesh. At each index either
set can be the bounded one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Distance

open Critical Scaling MeasureTheory Filter
open Cell (Row read mean information)
open Strong.Mesh (field)
local notation "Ω" => SpinConfiguration 2

def Gap (A B : ℕ → Set Site) : Prop :=
  ∃ (M : ℕ) (n : ℕ → ℕ), ∀ᶠ i : ℕ in atTop, 1 ≤ n i ∧
    (A i ⊆ (box (M*n i) : Set Site) ∨ B i ⊆ (box (M*n i) : Set Site)) ∧
    ∀ x ∈ A i, ∀ y ∈ B i, 12 * (n i:ℝ) ≤ ‖x-y‖

def One (A B : ℕ → Set Site) (ν : ProbabilityMeasure Ω) (S : LatticeFamily)
    (z : Spacing → Spacing) (a : ℕ → Spacing) (b : ℕ → Cut) : Prop :=
  ∀ d : ℝ, 0 < d → ∀ᶠ j : ℕ in atTop, ∀ᶠ i : ℕ in atTop,
    ∀ Y : Ω → ℝ, Measurable Y → (∀ σ, Y σ ∈ Set.Icc (0:ℝ) 1) → DependsOn Y (B i) →
      let F := field S z (a i)
      (∫ σ, ((ν.toMeasure[Y | information (A i)]) σ -
        mean ν b j F Y (read b j (F σ)))^2 ∂ν.toMeasure) < d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Distance
end
