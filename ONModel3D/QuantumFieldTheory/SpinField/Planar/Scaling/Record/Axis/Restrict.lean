module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Interior
import Mathlib.Tactic.FieldSimp

/-! A one-sided mass ratio becomes an axial estimate in the opposite
direction using only the history at the denominator. Two such
estimates give the comparison needed at any temperature up to the
allowed cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open MeasureTheory NonGaussian Threshold
open Critical (pointDecayConstant pointDecayConstant_pos)
open Critical.Drop (Regular)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p q C c A B : ℝ} {r R : ℕ}

theorem density_of_ratio (h : Regular ν) (hr : 1 ≤ r) (hR : 1 ≤ R)
    (he : boxSum ν r / boxSum ν R ≤ C * ((r : ℝ)/R)^p) :
    boxDensity ν r ≤ C * ((R : ℝ)/r)^(3-p) * boxDensity ν R := by
  have hx : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hy : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  refine (div_le_div_of_nonneg_right ((div_le_iff₀ (regular_positive h R)).mp he)
    (by positivity : 0 ≤ (r : ℝ)^3)).trans_eq ?_
  rw [boxDensity,show (r : ℝ)/R = ((R : ℝ)/r)⁻¹ by rw [inv_div],
    Real.inv_rpow (by positivity),Real.rpow_sub (by positivity),Real.rpow_ofNat,div_pow]
  field_simp

theorem axial_of_ratio (h : Regular ν) (hr : 1 ≤ r) (hR : 1 ≤ R)
    (hC : 0 < C) (hc : 0 < c) (hl : c * boxDensity ν R ≤ axial ν R)
    (he : boxSum ν r / boxSum ν R ≤ C * ((r : ℝ)/R)^p) :
    axial ν r ≤ pointDecayConstant * C / c * ((R : ℝ)/r)^(3-p) * axial ν R := by
  have hs := pointDecayConstant_pos
  refine (regular_upper h hr).trans ((mul_le_mul_of_nonneg_left
    (density_of_ratio h hr hR he) hs.le).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
  exact le_of_eq (by field_simp)

/-- The constants do not depend on the state. In particular the
hypotheses on the box sums end at R, also for a moving mass cutoff. -/
theorem restricted (q : ℝ) (hp : 1 ≤ p) (hA : 0 < A) (hB : 0 < B) :
    ∃ (r₀ : ℕ) (c C : ℝ), 1 ≤ r₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ {ν : ProbabilityMeasure (SpinConfiguration 2)}, Regular ν →
      ∀ {r R : ℕ}, r₀ ≤ r → r ≤ R → Charge.Regular (boxSum ν) p A R →
        Charge.Regular (boxSum ν) p A r →
        boxSum ν R / boxSum ν r ≤ B * ((R : ℝ)/r)^q →
        c * ((R : ℝ)/r)^(3-q) * axial ν R ≤ axial ν r ∧
        axial ν r ≤ C * ((R : ℝ)/r)^(3-p) * axial ν R := by
  obtain ⟨r₀,d,hr₀,hd,hl⟩ := restricted_lower hp hA
  have hs := pointDecayConstant_pos
  refine ⟨r₀,(pointDecayConstant * B / d)⁻¹,pointDecayConstant * A / d,
    hr₀,by positivity,by positivity,?_⟩
  intro ν h r R hr hrR h₁ h₂ h₃
  have hx := hr₀.trans hr
  have hy := hx.trans hrR
  refine ⟨?_,axial_of_ratio h hx hy hA hd (hl h (hr.trans hrR) h₁)
    ((div_le_iff₀ (regular_positive h R)).mpr (h₁ _ hx hrR))⟩
  have ht := axial_of_ratio h hy hx hB hd (hl h hr h₂) h₃
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hx
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hy
  rw [show (r : ℝ)/R = ((R : ℝ)/r)⁻¹ by rw [inv_div],
    Real.inv_rpow (by positivity),mul_right_comm,← div_eq_mul_inv,
    le_div_iff₀ (by positivity)] at ht
  rw [mul_assoc,inv_mul_le_iff₀ (by positivity),mul_comm (((R : ℝ)/r)^(3-q))]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
