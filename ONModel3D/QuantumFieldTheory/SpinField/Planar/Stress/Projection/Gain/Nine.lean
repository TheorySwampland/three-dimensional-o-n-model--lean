module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Budget

/-!
# The odd gain with a fixed rectangular record budget
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement


open Critical Critical.Interaction Scaling NonGaussian MeasureTheory Filter
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {S : LatticeFamily} {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ : ℝ}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

theorem PanelStep.nine (hs : PanelStep hν) : NineStep hν := hs 9

theorem NineStep.single_of_regular (hs : NineStep hν) {η L : ℝ}
    (hη : 0 < η) (hL : 0 < L) (hg : ∀ R, Charge.Regular (boxSum ν) (3/2+η) L R) :
    Report.SingleBox ν :=
  Report.White.single_of_regular hν hη hL hg hs.predict

theorem NineStep.odd_of_regular (hs : NineStep hν) (ht : Current.BoundedTwist) {η L : ℝ}
    (hη : 0 < η) (hL : 0 < L) (hg : ∀ R, Charge.Regular (boxSum ν) (3/2+η) L R) :
    ∃ ε C : ℝ, 0 < ε ∧ ε < 1/2 ∧ 0 < C ∧ OddGain ν ε C :=
  oddGain_of_singleBox hν ht (hs.single_of_regular hη hL hg)

/-- No magnetic growth parameter is required beyond the scaling limit. -/
theorem NineStep.singleBox (hs : NineStep hν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) : Report.SingleBox ν := by
  obtain ⟨η,L,hη,hL,hg⟩ := strict_regular hν hS h
  exact hs.single_of_regular hη hL hg

theorem NineStep.oddGain (hs : NineStep hν) (ht : Current.BoundedTwist)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ ε C : ℝ, 0 < ε ∧ ε < 1/2 ∧ 0 < C ∧ OddGain ν ε C :=
  oddGain_of_singleBox hν ht (hs.singleBox hS h)

theorem NineStep.gains (hs : NineStep hν) (ht : Current.BoundedTwist)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ a b C D : ℝ, 0 < a ∧ 0 < b ∧ 0 < C ∧ 0 < D ∧ OddGain ν a C ∧ EvenGain ν b D := by
  obtain ⟨a,C,ha,_,hC,ho⟩ := hs.oddGain ht hS h
  obtain ⟨b,D,hb,hD,he⟩ := evenGain hν ht
  exact ⟨a,b,C,D,ha,hb,hC,hD,ho,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
