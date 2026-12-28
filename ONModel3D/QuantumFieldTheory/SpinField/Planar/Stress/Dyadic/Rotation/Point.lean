module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum

/-! # Quantitative rotations of point moments on the original lattice -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Critical NonGaussian Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open Scaling QFTInfra.Field.CorrelationFunction
open Real (exp)
open Grid (Law)

variable {ν : Law} {S : LatticeFamily} {z : Spacing → Spacing} {μ : FieldLaw 2}
    {F : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

theorem planeBound (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ F W K Δ) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ᶠ N : ℝ in atTop, ∀ R : ℝ, exp (N^200) ≤ R →
        ∀ m : ℕ, (m:ℝ) ≤ 2*N^α → PlaneBound ν R N m :=
  planeBound_of_cut hν hS h (fun _ => Spectrum.hasCut hν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
