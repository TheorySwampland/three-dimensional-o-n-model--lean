module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Recursion
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position.Visit

/-! The one-sided residence estimate used by the outer budget.
The logarithmic loss in radius is absorbed by an arbitrary exponent
loss. No assumption of regular charge-two scales is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence

open MeasureTheory Bridge.Arm

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ}

theorem axial_square_bound (hν : IsFreeBoundaryState betaChi ν) (hp : IsVisit betaChi P) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ,
      axialSquare P n ≤ B * ((n:ℝ)+1)^2 * Charge.mass ν (2^n) := by
  rw [StatisticalMechanics.free_unique hν Threshold.free_at_chi]
  exact square_of_position hp hp.axis_le hp.le_axis

/-- This bound applies throughout the exterior of each dyadic box. -/
theorem visit_le (hν : IsFreeBoundaryState betaChi ν) (hp : IsVisit betaChi P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : Site), (2:ℝ)^n ≤ ‖x‖ →
      P x ≤ C * ((n:ℝ)+1) * Real.sqrt (Charge.mass ν (2^n)) / Real.sqrt ((2:ℝ)^(3*n)) := by
  obtain ⟨B,hB,h⟩ := axial_square_bound hν hp
  refine ⟨Real.sqrt B,Real.sqrt_pos.mpr hB,fun n x hx => ?_⟩
  have hu := hp.le_axis (v := 2^n) (x := x) (by simpa only [Nat.cast_pow,Nat.cast_two])
  refine hu.trans ((le_div_iff₀ (by positivity : 0 < Real.sqrt ((2:ℝ)^(3*n)))).mpr ?_)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt hB.le,
    Real.sq_sqrt (Charge.mass_pos hν _).le,mul_comm _ ((2:ℝ)^(3*n))]
  exact h n

theorem visitBound (hν : IsFreeBoundaryState betaChi ν) (hp : IsVisit betaChi P)
    (hY : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      Real.logb 2 (Charge.mass ν (2^n)) ≤ ε * n + C) :
    ArmLoss.VisitBound (ArmLoss.pointLog P) :=
  visitBound_of_position hν hp hp.axis_le hp.le_axis hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence
end
