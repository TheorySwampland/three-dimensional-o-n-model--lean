module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Prism

/-! The two radial errors need only vanish after multiplication by the total field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory Filter
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {β ρ m : ℝ} {r : ℕ} [NeZero r]

def SmallEndpoint (N : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℕ+ → ℝ) : Prop :=
  Tendsto (fun L => (L.val : ℝ) * t L *
    radialError (Periodic.law N L β (r * L.val)) m) widths (𝓝 0) ∧
  Tendsto (fun L => (L.val : ℝ) * t L *
    errorAt N L β ρ m r (t L)) widths (𝓝 0)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
