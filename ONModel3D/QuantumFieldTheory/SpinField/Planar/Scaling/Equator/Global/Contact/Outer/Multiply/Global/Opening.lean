module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Division
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Small

/-! The open-region multiplication property combines local generation
inside the region with multiplicativity against separated supports. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Filter Loop.Time.Light

variable {V : Ultrafilter Index}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A compact reading inside an open region belongs after compression
to every algebra that covers it locally, and compresses multiplicatively
against a separated compact support for which the grid method applies. -/
def Opens (S₀ : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer) (N : Set ℂ → VonNeumannAlgebra H)
    (t : ℕ → ℝ) : Prop :=
  ∀ ⦃E K R : Set ℂ⦄, IsOpen E → IsCompact K → K ⊆ E → IsCompact R →
    Disjoint (closure E) R →
    ∀ ⦃M : VonNeumannAlgebra H⦄, Magnetic.Cover N E M →
    ∀ ⦃X Y⦄, Supported V t K X → Supported V t R Y → Grid.Method S₀ t R → Local S₀ M Y X

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
