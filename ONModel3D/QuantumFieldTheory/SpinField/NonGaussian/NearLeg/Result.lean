module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Induction
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Step.Far

/-! The two prescribed axial ends retain the magnetic density at the
outer scale. Sending that end to infinity gives the one-arm estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg

open MeasureTheory Bridge Threshold Qualification Long.Range
open Charge.Tail (radius)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ℝ} {P : Site → ℝ}

theorem axial_bound (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ A : ℝ, 0 < A ∧ ∀ i v : ℕ, i ≤ v → fourPoint ν 0 0 (site i) (site v) ≤
      A * boxDensity ν (2^v) * dyadicWeight (amplitude ν) ρ i := by
  obtain ⟨Z,hZ,h⟩ := control hν hρ hρ'
  refine ⟨Z,zero_lt_one.trans_le hZ,fun i v hiv => ?_⟩
  have he (j : ℕ) : ‖site j‖ = (2:ℝ)^j := by simpa [site] using Step.axis_norm (2^j)
  have hr : radius (site v) = 2^v := by
    have ht := (cast_radius (site v)).trans (he v)
    exact_mod_cast ht
  have ht := h i (site i) (site v) (he i).ge
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hiv).trans_eq (he v).symm)
  rw [hr] at ht
  exact ht

theorem visit_bound (hν : IsFreeBoundaryState betaChi ν) (hP : Arm.IsVisit betaChi P)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ K : ℝ, 0 < K ∧ ∀ i, P (site i) ≤ K * width ν ρ i := by
  obtain ⟨A,hA,hH⟩ := axial_bound hν hρ hρ'
  exact visit_upper hν hP hA hH

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg
end
