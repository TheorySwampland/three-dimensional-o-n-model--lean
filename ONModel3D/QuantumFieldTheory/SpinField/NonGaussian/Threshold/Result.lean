module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Result

/-! The outer records and the arm steps for the very same free state.
No remote-source or charge-growth assumption is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold

open Critical Filter MeasureTheory
open Budget (dyadicLog IsRecord)

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {F : Spacing → SpinConfiguration 2 → Field 2}

theorem records_of_vanishing (hν : IsFreeBoundaryState β ν)
    (hF : IsNormalized ν F) (hW : VanishingFourth ν F) :
    ∃ P, Bridge.Arm.IsVisit β P ∧
      ArmLoss.Steps (dyadicLog (boxSum ν)) (visitLog ν P) (axialLog ν P) ∧
      ∃ᶠ n in atTop, IsRecord (dyadicLog (boxSum ν)) (5/6) n ∧
        dyadicLog (boxSum ν) n ≤ 7/4 * n := by
  obtain ⟨P,hP⟩ := Bridge.Arm.boundary_visit β
  exact ⟨P,hP,arm_steps hν hP hF hW,outer_of_visit hν hP hF hW⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
