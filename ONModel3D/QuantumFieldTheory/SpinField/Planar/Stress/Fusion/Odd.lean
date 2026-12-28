module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Radial

/-!
# Simplicity of the first odd magnetic energy

The common exterior response of each separated odd packet determines
the two coefficients of its single-leg term. At the magnetic energy
these two pairings detect any radial vector annihilating even words.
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

theorem simple_of_conformal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) : Simple K Δ :=
  (leading_of_conformal hν hS h).simple hν hS h

theorem eigen_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    {x : Space (magneticExtension K) Δ} (hx : Eigen (magneticExtension K) Δ Δ x)
    (he : ∀ a : Word, Even a.length → ⟪x, vector (magneticExtension K) Δ a⟫_ℝ = 0)
    (hs : ∀ a : Word, a.length = 1 → ⟪x, vector (magneticExtension K) Δ a⟫_ℝ = 0) :
    x = 0 :=
  simple_of_conformal hν hS h hx he hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
