module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Definition

/-! Signed integer charges and their axial readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar

/-- The unit complex spin, with the positive first axis at angle zero. -/
def phase (s : Spin 2) : ℂ :=
  (s.val 0 : ℂ) + Complex.I * (s.val 1 : ℂ)

namespace IntegerCharge

open MeasureTheory
open scoped ComplexConjugate

/-- Charge zero contributes the identity and can be omitted from a word. -/
abbrev Charge : Type := {q : ℤ // q ≠ 0}

/-- Real part of the charge-|q| two-point function at displacement R
on a coordinate axis. The free state is invariant under conjugation. -/
def axis (ν : ProbabilityMeasure (SpinConfiguration 2)) (q : Charge) (R : ℕ) : ℝ :=
  ∫ σ, (phase (σ 0) ^ q.val.natAbs *
    conj (phase (σ (Pi.single 0 (R : ℤ))) ^ q.val.natAbs)).re ∂ν.toMeasure

end IntegerCharge
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar
end
