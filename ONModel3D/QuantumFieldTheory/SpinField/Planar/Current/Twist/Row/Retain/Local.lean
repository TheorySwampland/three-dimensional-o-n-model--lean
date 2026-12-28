module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

/-! One choice of the relative width exponent and one tolerance
at each scale give the required arrival estimates for every selected
joint limit in the profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local

open MeasureTheory Filter NonGaussian
open NearLeg (width)
open Qualification (amplitude)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {M : ℕ} {P : ℕ → Prop}

theorem exists_supplied (hν : IsFreeBoundaryState betaChi ν)
    (hscope : Long.Profile.Scope ν η P) (hη : 0 < η) (hη' : η < 1/8) (hM : 16 ≤ M) :
    ∃ p C : ℝ, ∃ hp : 0 ≤ p, ∃ hp' : p < 3, 0 ≤ C ∧
      (∀ᶠ v : ℕ in atTop, P v → width ν p v ≤ C * amplitude ν (2^v)) ∧
      ∃ δ : ℕ → ℝ, (∀ v, 0 < δ v) ∧ (∀ v, δ v ≤ allowance hν hp hp' v) ∧
        Arrival.SuppliedOn hν η M p (request ν δ) P := by
  obtain ⟨p,C,hp,hp',hC,hb⟩ := hscope.bounds
  have hp₀ : 0 ≤ p := by linarith only [hp,hη']
  have hw : ∀ᶠ v : ℕ in atTop, P v → width ν p v ≤ C * amplitude ν (2^v) := by
    filter_upwards [hb 0] with v hi hr
    simpa only [Nat.sub_zero,Nat.cast_zero,mul_zero,Real.rpow_zero,mul_one] using
      (hi hr 0 le_rfl).charged
  exact ⟨p,C,hp₀,hp',hC.le,hw,supplied_of_calm_on hν hscope hη hη' hp₀ hp' hM hC.le hw
    (Retain.Calm.ways_state_on hν hscope hη hη' hp₀ hp' hC.le hM hw)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local
end
