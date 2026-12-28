module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Definition
public import ONModel3D.QuantumFieldTheory.Infrastructure.Lattice.MaximalCorrelation.Definition

/-!
# A strip paired with its reflection through a lattice plane
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price.Reflection

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology


def Control (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℝ) : Prop :=
  ∃ (n : ℕ) (C : ℝ), 2 ≤ n ∧ 0 < C ∧ ∀ᶠ r : ℕ in atTop,
    ∀ (a : ℤ) (E : Finset Site), E ⊆ band r →
      (∀ x ∈ E, ((r/n : ℕ) : ℤ) ≤ x 0 - a ∧ x 0 - a ≤ 2 * ((r/n : ℕ) : ℤ)) →
      (∫ σ, Real.exp ((2 * T^2 / boxSum ν (2*(3*r))) *
        ∑ x ∈ E, ∑ i : Fin 2, (σ x).val i * (σ (axisReflection 0 (2*a) x)).val i)
        ∂ν.toMeasure) ≤ C

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price.Reflection
end
