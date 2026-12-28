module

public import ONModel3D.QuantumFieldTheory.Infrastructure.Foundation.Euclidean
public import ONModel3D.QuantumFieldTheory.Infrastructure.Field.CorrelationFunction.Distribution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Kernels on configurations of distinct points
-/

@[expose] public section
noncomputable section
namespace QFTInfra.Field.CorrelationFunction

open QFTInfra.Foundation MeasureTheory
open scoped ContDiff

/-- A scalar correlation kernel at all orders. Only its restriction off the diagonals is prescribed. -/
abbrev ScalarKernel (d : ℕ) (K : Type*) : Type _ := (n : ℕ) → Config d n → K

/-- Joint kernels of ordered, labelled insertions, with values in a common scalar space. -/
abbrev SeparatedKernel (d : ℕ) (Label K : Type*) : Type _ :=
  (n : ℕ) → (Fin n → Label) → Config d n → K

/-- The distribution has the given smooth real density away from coincidences.
This condition leaves contact terms free. -/
def RepresentsOnDistinct {d n : ℕ} (S : Test d n →L[ℂ] ℂ) (K : Config d n → ℝ) : Prop :=
  ContDiffOn ℝ ∞ K {x | Function.Injective x} ∧
    ∀ f : Test d n, HasCompactSupport ⇑f →
      Disjoint (tsupport ⇑f) (coincidenceLocus d n) →
      let u := fun x => (K x : ℂ) * f x
      Integrable u volume ∧ S f = ∫ x, u x

end QFTInfra.Field.CorrelationFunction
end
