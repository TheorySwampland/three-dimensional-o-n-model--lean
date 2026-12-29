module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Magnetic.Definition
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! # Magnetic records separated by an open observation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation

open MeasureTheory Filter
open QFTInfra.Foundation Strong.Magnetic

/-- A finite collection of open coordinate cubes with disjoint closures.
The metric on the three physical coordinates is the supremum metric. -/
structure Patch (W X : Set (Point 2)) : Prop where
  compact : IsCompact (closure X)
  subset : closure X ⊆ W
  shape : ∃ I : Type, ∃ _ : Finite I, ∃ D : I → Set (Point 2),
    (∀ i, ∃ (c : Point 2) (r : ℝ), 0 < r ∧ D i = Metric.ball c r) ∧
    Pairwise (fun i j => Disjoint (closure (D i)) (closure (D j))) ∧ X = ⋃ i, D i

/-- Factorization on real exponentials of compact magnetic readings. -/
def Split (μ : FieldLaw 2) (U V W : Set (Point 2)) : Prop :=
  ∀ (f : Window U) (g : Window V),
    let X := fun ω : Field 2 => Real.exp (ω f.val)
    let Y := fun ω : Field 2 => Real.exp (ω g.val)
    μ.toMeasure[X * Y | info W] =ᵐ[μ.toMeasure]
      μ.toMeasure[X | info W] * μ.toMeasure[Y | info W]

/-- Conditional independence on all square-integrable regional readings. -/
def Conditional (μ : FieldLaw 2) (U V W : Set (Point 2)) : Prop :=
  ∀ X Y : Field 2 → ℝ, Measurable[info U] X → Measurable[info V] Y →
    MemLp X 2 μ.toMeasure → MemLp Y 2 μ.toMeasure →
    μ.toMeasure[X * Y | info W] =ᵐ[μ.toMeasure]
      μ.toMeasure[X | info W] * μ.toMeasure[Y | info W]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation
end
