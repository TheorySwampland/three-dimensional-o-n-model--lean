module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A pointwise majorant for the regularized entropy integrand at both ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Envelope

open MeasureTheory Set

def bound (C p t : ℝ) :=
  if t ≤ Real.exp (-2) then 2*t^(-(3:ℝ)/4)+C/(t*((-Real.log t)/2)^p)
  else 1/t-1/(1+t)

theorem small {t : ℝ} (ht : 0 < t) (hu : t ≤ Real.exp (-2)) :
    1 ≤ (-Real.log t)/2 ∧ Real.exp ((-Real.log t)/2) = t*(t^(-(3:ℝ)/4))^2 := by
  constructor
  · have h := Real.log_le_log ht hu
    rw [Real.log_exp] at h
    linarith
  · rw [Real.rpow_def_of_pos ht, sq, ← Real.exp_add,
      ← Real.exp_log ht, ← Real.exp_add, Real.log_exp]
    congr 1
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Envelope
end
