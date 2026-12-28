module

public import ONModel3D.QuantumFieldTheory.Infrastructure.Field.CorrelationFunction.Separated

/-! Reflection positivity of real bosonic correlation functions on
distinct Euclidean configurations. The reflection of a component is
supplied separately from the reflection of the insertion point. -/

@[expose] public section
noncomputable section
namespace QFTInfra.Field.CorrelationFunction.SeparatedKernel

open QFTInfra.Foundation

/-- A product localized at distinct positive Euclidean times or at
different spatial points on the same positive-time slice. -/
structure PositiveWord (d : ℕ) (I : Type*) where
  /-- The vacuum is represented by the empty word. -/
  length : ℕ
  /-- One field label, including polarization, at each point. -/
  label : Fin length → I
  /-- Euclidean positions. -/
  point : Config d length
  distinct : Function.Injective point
  positive : ∀ i, 0 < point i 0

variable {d : ℕ} {I : Type*}

/-- Reflect every entry of the first product, including its polarization.
Permutation symmetry makes reversal of the reflected block immaterial. -/
def reflectedPairing (G : SeparatedKernel d I ℝ) (θ : Point d → Point d)
    (star : I → I) (a b : PositiveWord d I) : ℝ :=
  G (a.length + b.length) (Fin.append (star ∘ a.label) b.label)
    (Fin.append (θ ∘ a.point) b.point)

/-- Positivity for all real linear combinations of positive-time products,
including combinations of different orders. -/
def IsReflectionPositive (G : SeparatedKernel d I ℝ) (θ : Point d → Point d)
    (star : I → I) : Prop :=
  ∀ n (w : Fin n → PositiveWord d I) (c : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, c i * c j * G.reflectedPairing θ star (w i) (w j)

end QFTInfra.Field.CorrelationFunction.SeparatedKernel
end
