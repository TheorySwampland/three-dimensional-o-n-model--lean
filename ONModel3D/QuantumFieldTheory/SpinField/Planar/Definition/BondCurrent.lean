module

public import ONModel3D.Definition.SpinSpectrum
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Definition

/-!
# The planar spin current

A positive bond joins x to x + eᵢ. The angle is measured in radians,
and the inverse temperature is already included in the current.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current

open Critical NonGaussian MeasureTheory QFTInfra.Foundation

/-- The infinitesimal counterclockwise rotation J(v₀,v₁) = (−v₁,v₀). -/
def generator : SpinSpace 2 →L[ℝ] SpinSpace 2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single 1 1) -
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single 0 1)

/-- The real angular current β sin(θ(x+eᵢ) − θ(x)) used in the twist response. -/
def bond (β : ℝ) (i : Fin 3) (x : Site) (σ : SpinConfiguration 2) : ℝ :=
  StatisticalMechanics.Stiffness.current β generator i x σ

/-- The product of the two real currents on parallel, equally oriented bonds. -/
def bondPair (ν : ProbabilityMeasure (SpinConfiguration 2)) (β : ℝ)
    (i : Fin 3) (x : Site) : ℝ :=
  ∫ σ, bond β i 0 σ * bond β i x σ ∂ν.toMeasure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current
end
