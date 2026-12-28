module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Local

/-! Single-colour magnetic monomials which avoid the inversion centre. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open MeasureTheory Filter
open scoped Topology InnerProductSpace

open Critical QFTInfra.Foundation

def punctured (x : Point 2) (r : ℝ) (μ : FieldLaw 2) : Set (Space μ) :=
  {P | ∃ n, ∃ l : Fin n → Fin 2, ∃ f : Fin n → RealTest,
    (∀ i, HasCompactSupport ⇑(f i) ∧ x ∉ tsupport ⇑(f i) ∧
      ∀ y ∈ tsupport ⇑(f i), Critical.Interaction.radius (y-x) < r) ∧
    ∀ᵐ ω ∂μ.toMeasure, P ω = ∏ i, ω (componentTest (l i) (f i))}

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
