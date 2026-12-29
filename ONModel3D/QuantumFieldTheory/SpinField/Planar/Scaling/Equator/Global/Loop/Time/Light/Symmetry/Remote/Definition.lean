module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Product
public import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-! # Spatial splitting of separated regions -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open Lower.Splitting (Product rep)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded collar admits a tensor representation of the interior
algebra and the commutant of the exterior collar. -/
def Spatial (M : Set ℂ → VonNeumannAlgebra H) : Prop :=
  ∀ {D E : Set ℂ}, IsOpen D → D.Nonempty → IsOpen E → Bornology.IsBounded E → closure D ⊆ E →
    ∃ e : H ≃ₗᵢ[ℂ] Product H, ∀ a ∈ M D, ∀ b ∈ (M E).commutant,
      ∀ x, e (a (b x)) = rep a b (e x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
