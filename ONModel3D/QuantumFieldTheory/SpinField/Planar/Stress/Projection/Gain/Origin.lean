module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Nine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Origin

/-!
# A centered criterion for the strict odd mirror estimate
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement


open Critical Critical.Interaction NonGaussian MeasureTheory Scaling
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {S : LatticeFamily} {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ : ℝ}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

theorem OriginStep.singleBox (hs : OriginStep hν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) : Report.SingleBox ν := by
  obtain ⟨η,L,hη,hL,hg⟩ := strict_regular hν hS h
  exact Report.White.single_of_regular hν hη hL hg hs.predict

theorem OriginStep.oddGain (hs : OriginStep hν) (ht : Current.BoundedTwist)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ ε C : ℝ, 0 < ε ∧ ε < 1/2 ∧ 0 < C ∧ OddGain ν ε C :=
  oddGain_of_singleBox hν ht (hs.singleBox hS h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
