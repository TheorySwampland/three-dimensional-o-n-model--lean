module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! Spatial reflection on two independent copies of the infinite-volume
state. Both copies use the same lattice plane. Observables may depend
jointly on the copies and use different finite supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped ComplexConjugate

abbrev Pair := SpinConfiguration 2 × SpinConfiguration 2

def mirror (i : Fin 3) (k : ℤ) (z : Pair) : Pair :=
  (z.1 ∘ axisReflection i k, z.2 ∘ axisReflection i k)

/-- Continuity and dependence on finitely many sites in the specified region. -/
structure Local (S : Set Site) (F : Pair → ℂ) : Prop where
  continuous : Continuous F
  support : ∃ A : Set Site, A.Finite ∧ A ⊆ S ∧ ∀ z w : Pair,
    Set.EqOn z.1 w.1 A → Set.EqOn z.2 w.2 A → F z = F w

/-- The real bilinear form induced by the complex reflected pairing. -/
def form (ν : State) (i : Fin 3) (k : ℤ) (F G : Pair → ℂ) : ℝ :=
  ∫ z, (conj (F (mirror i k z)) * G z).re ∂ν.toMeasure.prod ν.toMeasure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect
end
