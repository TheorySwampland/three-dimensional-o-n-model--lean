module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Resolution

/-! The deterministic inputs to the joint likelihood estimate.
Only diagonal magnetic costs and the mean of the new trial use the
exponent that depends on the width of a step. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row

open Finset Scale
open Trial.Magnetic (Tag)

structure Estimates (ν : State) (A : Finset Tag) (j₀ : Tag) (D : Finset White.Tag)
    (b : ↥D → Tag) (m : Tag → ℝ) (N α h H : ℝ) : Prop where
  old : (∑ j ∈ A, ∑ k ∈ A.erase j, B ν j k ^ 2) ≤ H * N^(-(margin α / 512))
  means : (∑ j ∈ A, m j ^ 2) ≤ H * N^(-(margin α / 512))
  white : (∑ d : ↥D, m (b d) ^ 2) ≤ H * N^(-(margin α / 512))
  mixed : (∑ j ∈ A, ∑ d : ↥D, B ν j (b d) ^ 2) ≤ H * N^(-(margin α / 512))
  block : (∑ d : ↥D, ∑ e : ↥D, B ν (b d) (b e) ^ 2) ≤ H * N^(-(margin α / 512))
  trial : (∑ j ∈ A, B ν j₀ j ^ 2) ≤ H * N^(-(margin α / 512))
  cross : (∑ d : ↥D, B ν j₀ (b d) ^ 2) ≤ H * N^(-(margin α / 512))
  diagonal : ∀ j ∈ insert j₀ A, B ν j j ≤ H * N^(-(sigma α h / 2))
  trialMean : m j₀ ^ 2 ≤ H * N^(-(sigma α h / 2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row
