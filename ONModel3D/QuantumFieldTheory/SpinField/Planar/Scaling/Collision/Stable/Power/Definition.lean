module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Definition

/-! Inserting a power of one positive charge, with arbitrary complex
coefficients. The same ordered negative word is retained throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable

variable {I : Type}

/-- Evaluate a power by summing over all ordered choices of its labels. -/
def eval (F : Data I) {J : Type} [Fintype J] (x : J → I) (c : J → ℂ)
    (P N : List I) (k : ℕ) : ℂ :=
  ∑ u : Fin k → J, (∏ i, c (u i)) * F (List.ofFn (x ∘ u) ++ P) N

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable
end
