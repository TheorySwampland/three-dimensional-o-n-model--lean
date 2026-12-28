module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Kelvin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Place

/-! Radial positivity for finite families of real magnetic
windows. All windows are compactly supported in a punctured ball.
The readout may be any bounded continuous function of the tuple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere

open MeasureTheory Critical QFTInfra.Foundation
open Stress.Multiple.Expansion.Window (kelvin)

def observe {I : Type} (j : I → Fin 2) (f : I → RealTest)
    (F : (I → ℝ) → ℝ) (ω : Field 2) :=
  F (fun i => ω (componentTest (j i) (f i)))

def Inside {I : Type} (f : I → RealTest) : Prop :=
  ∀ i, UniqueCFT.Kelvin.Good (f i) ∧
    ∀ x ∈ tsupport ⇑(f i), Critical.Interaction.radius x < 1

def Positive (μ : FieldLaw 2) (Δ : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (j : I → Fin 2) (f : I → RealTest) (F : (I → ℝ) → ℝ),
    Inside f → Continuous F → (∃ C : ℝ, ∀ x, |F x| ≤ C) →
      0 ≤ ∫ ω, observe j f F ω * observe j (kelvin Δ ∘ f) F ω ∂μ.toMeasure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere
end
