module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Free.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Outer

/-! Both separated dipole estimates and the encounter bound in the
charge criterion hold for the actual free state. Thus the Wick
alternative alone forces subpower growth of the second harmonic. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian

open Filter MeasureTheory Critical Budget

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {F : Spacing → SpinConfiguration 2 → Field 2} {P : Site → ℝ}

theorem Charge.mass_of_vanishing (hν : IsFreeBoundaryState β ν)
    (hF : IsNormalized ν F) (hW : VanishingFourth ν F) :
    ∀ p : ℝ, 0 < p → ∃ K : ℝ, ∀ n : ℕ, Real.logb 2 (Charge.mass ν (2^n)) ≤ p * n + K :=
  Charge.subpower hν hF hW (Dipole.fixed_leg_bound hν) (Dipole.across_bound hν)
    (fun _ hp => Encounter.encounter_bound hν hp (Real.one_le_rpow (by norm_num) hp.le))

theorem Threshold.outer_of_visit (hν : IsFreeBoundaryState β ν)
    (hP : Bridge.Arm.IsVisit β P) (hF : IsNormalized ν F) (hW : VanishingFourth ν F) :
    ∃ᶠ n : ℕ in atTop, IsRecord (dyadicLog (boxSum ν)) (5/6) n ∧
      dyadicLog (boxSum ν) n ≤ 7/4 * n :=
  Threshold.outer_of_subpower hν hP hF hW (Charge.mass_of_vanishing hν hF hW)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian
