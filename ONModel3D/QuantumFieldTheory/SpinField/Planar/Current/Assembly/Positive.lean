module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Limit

/-!
# The spin-one coefficient is positive

A bond limit has a nonzero response to the exchange of two colors.
Recovery of one cube from magnetic records turns this response into a
lower bound for the antisymmetric four-spin square.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly

open Critical.Interaction hiding radius
open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation
open QFTInfra.Field.CorrelationFunction
open SpinOne (spinOneValue hasSpinOne)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

theorem spinOneValue_pos (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hc : Recovery.CubeRecovery ν S z μ) : 0 < spinOneValue (K 4) Δ := by
  obtain ⟨φ, hφ, H, hH⟩ :=
    Lattice.Bound.exists_limit hν hS h ht Lattice.Contact.harmonic_vanishing
  have ha : Vanishing (Lattice.Contact.harmonic ∘ φ) :=
    Lattice.Contact.harmonic_vanishing.comp hφ.tendsto_atTop
  obtain ⟨i, u, x, y, hi, hne⟩ := exists_response hν hS h hH ha
  exact Lattice.Identify.spinOne_pos hν hS h ht hc (hasSpinOne hν hS h) ha hH
    ⟨i, ![u, x, y], hi, hne⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly
end
