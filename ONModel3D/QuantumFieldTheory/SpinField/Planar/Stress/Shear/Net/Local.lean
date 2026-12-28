module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition
public import Mathlib.MeasureTheory.Function.L2Space

/-! A local magnetic observable is an ordinary square-integrable
function of the field. Locality is expressed as approximation in L²
by products of magnetic windows strictly inside the indicated ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

abbrev Space (μ : FieldLaw 2) := Lp ℝ 2 μ.toMeasure

def Inside (x : Point 2) (r : ℝ) (f : SpinTest 2) : Prop :=
  HasCompactSupport ⇑f ∧ ∀ y ∈ tsupport ⇑f, Critical.Interaction.radius (y - x) < r

def monomial (x : Point 2) (r : ℝ) (μ : FieldLaw 2) : Set (Space μ) :=
  {P | ∃ n, ∃ f : Fin n → SpinTest 2, (∀ i, Inside x r (f i)) ∧
    ∀ᵐ ω ∂μ.toMeasure, P ω = ∏ i, ω (f i)}

def localSpace (μ : FieldLaw 2) (x : Point 2) (r : ℝ) : Submodule ℝ (Space μ) :=
  (Submodule.span ℝ (monomial x r μ)).topologicalClosure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net
end
