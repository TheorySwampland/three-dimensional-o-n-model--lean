module

public import ONModel3D.QuantumFieldTheory.Infrastructure.Field.CorrelationFunction.Separated
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Euclidean covariance of separated correlators
-/

@[expose] public section
noncomputable section
namespace QFTInfra.Field.CorrelationFunction

open QFTInfra.Foundation

/-- The component action is supplied by the model. Positions and component labels
are transported together. The allowed orthogonal transformations may exclude reflections. -/
def EuclideanCovariant {d : ℕ} {Label K : Type*} (G : SeparatedKernel d Label K)
    (allowed : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ → Prop)
    (act : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ → Label → Label) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Label) (x : Config d n), Function.Injective x →
    ∀ Q, Q.transpose * Q = 1 → allowed Q → ∀ b : Point d,
      G n (act Q ∘ l) (fun i => Q.mulVec (x i) + b) = G n l x

end QFTInfra.Field.CorrelationFunction
end
