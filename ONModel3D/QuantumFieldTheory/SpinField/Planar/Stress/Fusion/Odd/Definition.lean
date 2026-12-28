module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Eigen

/-!
# A uniqueness test at the first magnetic energy

An odd radial state at energy Δ is determined by its pairings with
single magnetic legs. The even-word condition includes the vacuum.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Critical Critical.Interaction Scaling NonGaussian Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Insertion.Radial
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

def Simple (K : Kernel 2) (Δ : ℝ) : Prop :=
  ∀ {x : Space (magneticExtension K) Δ}, Eigen (magneticExtension K) Δ Δ x →
    (∀ a : Word, Even a.length → ⟪x, vector (magneticExtension K) Δ a⟫_ℝ = 0) →
    (∀ a : Word, a.length = 1 → ⟪x, vector (magneticExtension K) Δ a⟫_ℝ = 0) →
    x = 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
