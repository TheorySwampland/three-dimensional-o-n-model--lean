module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Tensor.Correlation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Tensor.Prediction

/-! # The fixed local tensor of the stress construction

For a calibration with constant normalization the matrix of six pairs at
the two base widths is a local tensor. Its words with spins converge to
the continuum stress kernel, and its prediction from a large cube decays
with the third power of the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open QFTInfra.Field.CorrelationFunction
open Stress.Fixed Stress.Fixed.Construction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Critical.Interaction.Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Stress.Insertion} {D : Calibration}
    {u : Part → ℝ}

/-- All properties of the calibrated tensor used in the joint limit. -/
theorem localTensor_properties (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hL : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (hu : HasConstantNormalization ν S z Δ B G T D u) :
    IsLocalTensor ν (localTensor Δ B z D u) ∧
      HasLatticeCorrelations ν (stressObservable z (localTensor Δ B z D u)) G ∧
      ∃ C : ℝ, ∃ q₀ : ℕ, ∀ i j : Fin 3, ∀ q : ℕ, q₀ ≤ q →
        (q : ℝ) ^ 3 * prediction (fun σ => localTensor Δ B z D u σ i j) q ≤ C :=
  ⟨isLocalTensor Δ B z D u hν, hasLatticeCorrelations hL.continuum.conformal hu.limits,
    prediction_localTensor hν hS h hL hu⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
