module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Step.Near
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Free
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Criterion

/-! The upper estimate at the five-sixths records of growth/outer.md.
An initial gap in the long-interval selection is allowed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold

open Critical Filter MeasureTheory StatisticalMechanics
open Budget (dyadicLog IsRecord)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {F : Spacing → SpinConfiguration 2 → Field 2} {P : Site → ℝ}

theorem directed_window (hν : IsFreeBoundaryState betaChi ν) : Step.WindowBound ν := by
  rw [free_unique hν free_at_chi]
  exact fun y x => Bridge.Window.free_weighted betaChi_pos y 0 x

/-- One arm profile and both kinds of scale comparisons. -/
theorem arm_steps (hν : IsFreeBoundaryState betaChi ν) (hP : Bridge.Arm.IsVisit betaChi P)
    (hF : IsNormalized ν F) (hW : VanishingFourth ν F) :
    ArmLoss.Steps (dyadicLog (boxSum ν)) (visitLog ν P) (axialLog ν P) :=
  Step.steps hν hP (directed_window hν) hF hW

theorem outer_of_subpower (hν : IsFreeBoundaryState betaChi ν)
    (hP : Bridge.Arm.IsVisit betaChi P) (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hY : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      Real.logb 2 (Charge.mass ν (2^n)) ≤ ε * n + C) :
    ∃ᶠ n : ℕ in atTop, IsRecord (dyadicLog (boxSum ν)) (5/6) n ∧
      dyadicLog (boxSum ν) n ≤ 7/4 * n :=
  ArmLoss.frequently_outer hν (arm_steps hν hP hF hW) (Residence.visitBound hν hP hY)

/-- The three finite-scale charge estimates supply precisely the growth
bound needed at the initial radius. -/
theorem outer_of_charge (hν : IsFreeBoundaryState betaChi ν)
    (hP : Bridge.Arm.IsVisit betaChi P) (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hleg : Charge.FixedLegBound ν) (hx : Charge.AcrossBound ν)
    (ho : ∀ p : ℝ, 0 < p → Charge.EncounterBound ν p ((2:ℝ)^p)) :
    ∃ᶠ n : ℕ in atTop, IsRecord (dyadicLog (boxSum ν)) (5/6) n ∧
      dyadicLog (boxSum ν) n ≤ 7/4 * n :=
  outer_of_subpower hν hP hF hW (Charge.subpower hν hF hW hleg hx ho)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
