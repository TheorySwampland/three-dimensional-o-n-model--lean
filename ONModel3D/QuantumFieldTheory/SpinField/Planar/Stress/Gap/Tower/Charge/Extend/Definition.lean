module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Flux.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Velocity

/-! # Agreement with a shell insertion at one physical mirror -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ι : Type} {n : ℕ → ℕ} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {τ : Fin 3 × Fin 3 → ι}
    {i j : ι} {v : Tier.Ward.Velocity} {t h : ℝ} {m : ℕ} {y : Config 2 m}

/-- The difference has vanishing reflected square at one fixed height. -/
def Matches (ν : ProbabilityMeasure (SpinConfiguration 2)) (Y : ι → PointSource n)
    (i j : ι) (τ : Fin 3 × Fin 3 → ι) (v : Tier.Ward.Velocity) (t h : ℝ) : Prop :=
  Tendsto (fun k => form ν ⌊h * n k⌋₊
    ((Y j).X k - Flux.F Y i τ (weight v.field Visitor.cutoff) v.degree t k)
    ((Y j).X k - Flux.F Y i τ (weight v.field Visitor.cutoff) v.degree t k))
    atTop (𝓝 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
