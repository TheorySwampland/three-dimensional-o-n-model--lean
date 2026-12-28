module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Definition

/-!
# A separated magnetic word between two fixed source insertions
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading

open Filter MeasureTheory
open Critical NonGaussian Scaling QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {m : ℕ} {ι E : Type} {ρ : E → ι} {σ : Fin 2 → ι}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {l : Fin m → Fin 2}
    {x y : E} {a : Fin m → Space} {ζ : Config 2 m} {Δ : ℝ}

def labels (ρ : E → ι) (σ : Fin 2 → ι) (l : Fin m → Fin 2) (x y : E) : Fin (m+2) → ι :=
  Fin.cons (ρ x) (Fin.cons (ρ y) (σ ∘ l))

def place (ζ : Config 2 m) : Config 2 (m+2) :=
  Fin.cons 0 (Fin.cons (PointSource.image (1/2)) ζ)

/-- The physical kernel, before changing coordinates on the magnetic legs. -/
def correl (H : PointSource.Collection ι) (ρ : E → ι) (σ : Fin 2 → ι)
    (l : Fin m → Fin 2) (x y : E) (a : Fin m → Space) : ℝ :=
  H (m+2) (labels ρ σ l x y) (place (WithLp.ofLp ∘ a))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading
end
