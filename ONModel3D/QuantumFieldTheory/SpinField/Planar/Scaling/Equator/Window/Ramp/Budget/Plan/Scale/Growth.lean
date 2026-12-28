module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log
import Mathlib.Tactic.Ring

/-! One set of constants for the two axial harmonics and the actual
box susceptibility. The relative amplitude uses the full dot product
in the denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale

open MeasureTheory NonGaussian Threshold Qualification

abbrev State := ProbabilityMeasure (SpinConfiguration 2)

def relative (ν : State) (r : ℕ) := amplitude ν r / axial ν r

structure Growth (ν : State) (α C : ℝ) : Prop where
  free : IsFreeBoundaryState betaChi ν
  pos : 0 < α
  small : α ≤ 1/8
  constant : 1 ≤ C
  density : ∀ r : ℕ, 1 ≤ r →
    axial ν r ≤ C * boxDensity ν r ∧ boxDensity ν r ≤ C * axial ν r
  magnetic : ∀ r R : ℕ, 1 ≤ r → r ≤ R →
    ((R:ℝ)/r)^(1+α) ≤ C * (axial ν r / axial ν R)
  gain : ∀ r R : ℕ, 1 ≤ r → r ≤ R →
    ((R:ℝ)/r)^α ≤ C * (relative ν r / relative ν R)
  harmonic : ∀ r R : ℕ, 1 ≤ r → r ≤ R →
    amplitude ν r / amplitude ν R ≤ C * ((R:ℝ)/r)^(3/2-α)

variable {ν : State} {α C : ℝ} {r R : ℕ}

theorem relative_pos (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) :
    0 < relative ν r := div_pos (amplitude_pos hν _) (axial_pos hν _)

theorem relative_ratio (ν : State) (r R : ℕ) :
    relative ν r / relative ν R =
      (amplitude ν r / amplitude ν R) / (axial ν r / axial ν R) :=
  div_div_div_comm ..

namespace Growth

variable (a : Growth ν α C)
include a

theorem constant_pos : 0 < C := zero_lt_one.trans_le a.constant

theorem volume (hr : 1 ≤ r) :
    (r:ℝ)^3 * axial ν r ≤ C * boxSum ν r ∧
      boxSum ν r ≤ C * ((r:ℝ)^3 * axial ν r) := by
  obtain ⟨hl,hu⟩ := a.density r hr
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  rw [boxDensity,← mul_div_assoc,le_div_iff₀ (by positivity)] at hl
  rw [boxDensity,div_le_iff₀ (by positivity)] at hu
  rw [mul_comm _ (axial ν r),← mul_assoc]
  exact ⟨hl,hu⟩

theorem relative_upper (hr : 1 ≤ r) (hR : r ≤ R) :
    relative ν r / relative ν R ≤ C^2 * ((R:ℝ)/r)^(1/2 - 2*α) := by
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hq : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hR)
  have ht := div_pos hq hp
  have hc := a.constant_pos
  rw [relative_ratio,div_le_iff₀ (div_pos (axial_pos a.free _) (axial_pos a.free _))]
  refine (a.harmonic r R hr hR).trans ?_
  rw [show (3:ℝ)/2-α = (1/2-2*α)+(1+α) by ring,Real.rpow_add ht,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (a.magnetic r R hr hR)
    (by positivity : 0 ≤ C * ((R:ℝ)/r)^(1/2-2*α))).trans_eq (by ring)

end Growth

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
end
