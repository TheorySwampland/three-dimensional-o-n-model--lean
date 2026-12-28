module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Positive

/-!
# The remaining inputs of the XY current

At one magnetic limit the current needs the recovery of one cube from
magnetic records, a kernel with point splitting at the spin-one
coefficient, and the convergence of the bond correlations to this kernel.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly

open Critical.Interaction hiding radius
open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation
open QFTInfra.Field.CorrelationFunction
open Current.Lattice (currentCoefficient IsLatticeCurrent SpinPairMeasurement)
open SpinOne (spinOneValue hasSpinOne)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

/-- A split kernel at the spin-one coefficient which is the limit of the
bond correlations. -/
def HasCurrentKernel (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (K : Kernel 2) (Δ : ℝ) : Prop :=
  ∃ G : Mixed, IsSplitKernel K Δ (spinOneValue (K 4) Δ) G ∧
    HasLatticeCorrelations ν (observable z) G

/-- One current for the bond and the spin pair, with one coefficient. -/
theorem current_of_parts (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hc : Recovery.CubeRecovery ν S z μ) (hp : HasCurrentKernel ν z K Δ) :
    ∃ (C B : ℝ) (G : Mixed) (L : Insertion),
      IsLatticeCurrent ν S z μ K Δ C G L ∧ SpinPairMeasurement ν K Δ C B G := by
  obtain ⟨G, hG, hu⟩ := hp
  have hB := (spinOneValue_pos hν hS h ht hc).ne'
  have h₁ := hasSpinOne hν hS h
  exact ⟨_, _, G, _, latticeCurrent_of_parts hν hS h ht hB h₁ hG hu,
    measurement_of_parts hν hS h ht hB h₁ hG hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly
end
