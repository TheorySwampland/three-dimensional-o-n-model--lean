module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin.Result

/-! The finite graph loss estimate on every sufficiently large outer record
under vanishing of the normalized fourth cumulant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin

open Filter MeasureTheory NonGaussian
open Critical (Spacing)
open Height.Local (outerRecord)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Spacing → SpinConfiguration 2 → Field 2} {ρ γ : ℝ}

theorem price_after (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (hρ : 0 ≤ ρ) (hu : ρ < 3) (hg : γ < 1) :
    ∃ (C : ℝ) (b : ℕ), 0 < C ∧ ∀ d > b,
      ∀ᶠ v : ℕ in atTop, outerRecord ν v → Estimate ν ρ γ C d v := by
  obtain ⟨C,b,hC,hb⟩ := price_after_on hν
    (Long.Profile.Quiet.of_vanishing hν hF hW (fun _ => True)) hρ hu hg
  exact ⟨C,b,hC,fun d hd => (hb d hd).mono fun _ h => h trivial⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin
