module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Definition

/-! The angular moment polynomial after clearing the denominator
`4 ^ 11 * 11!`. The power of the energy records the parity of √2. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Finset

/-- The indices in a coefficient table are the exponents of energy, spin
and magnetic dimension, in that order. -/
abbrev Table := ℕ → ℕ → ℕ → ℤ

noncomputable def polynomial (C : Table) (Δ E l : ℝ) : ℝ :=
  ∑ a ∈ range 12, ∑ b ∈ range (12 - a), ∑ c ∈ range (12 - a - b),
    (C a b c : ℝ) * (if a % 2 = 0 then 1 else Real.sqrt 2) * E ^ a * l ^ b * Δ ^ c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
