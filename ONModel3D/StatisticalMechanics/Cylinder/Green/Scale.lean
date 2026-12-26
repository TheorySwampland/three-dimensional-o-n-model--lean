module

public import ONModel3D.StatisticalMechanics.Cylinder.Green.Positive
public import ONModel3D.StatisticalMechanics.Cylinder.Green.Zero
import Mathlib.Tactic

/-! Scale the unit-circle identities to an arbitrary positive real
period. The same change of variables applies at zero mass, even in
the zero-frequency summand. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Green

open MeasureTheory Real
open Complex (I)

variable {s x ω : ℝ} {r R M : ℕ}

theorem summand (hs : 0 < s) (x y ω : ℝ) :
    x / ((y/s)^2 + ω^2) / s = s * (x / (y^2 + (s*ω)^2)) := by
  have h : (y/s)^2 + ω^2 = (y^2 + (s*ω)^2) / s^2 := by
    rw [div_pow, mul_pow, add_div, mul_div_cancel_left₀ _ (by positivity : s^2 ≠ 0)]
  rw [h, div_div_eq_mul_div, div_right_comm _ _ s, sq s, ← mul_assoc,
    mul_div_cancel_right₀ _ hs.ne']
  ring

theorem time (hs : 0 < s) (hx : x ∈ Set.Ico (0:ℝ) s) (hω : 0 < ω) :
    HasSum (fun j : ℤ => Real.cos (2*π*j*x/s) / ((2*π*j/s)^2 + ω^2) / s)
      ((Real.exp (-(x*ω)) + Real.exp (-((s-x)*ω))) /
        (2*ω*(1 - Real.exp (-(s*ω))))) := by
  have ht : x/s ∈ Set.Ico (0:ℝ) 1 :=
    ⟨div_nonneg hx.1 hs.le, (div_lt_one hs).mpr hx.2⟩
  have h := (positive (mul_pos hs hω) ht).mul_left s
  have h₁ : -(s*ω)*(x/s) = -(x*ω) := by field_simp
  have h₂ : -(s*ω)*(1-x/s) = -((s-x)*ω) := by field_simp
  rw [h₁,h₂,scale, ← mul_assoc (2:ℝ) s, mul_comm (2:ℝ) s, mul_assoc s,
    mul_assoc s, ← mul_div_assoc, mul_div_mul_left _ _ hs.ne'] at h
  exact h.congr_fun fun j => by rw [summand hs, div_eq_mul_inv (2*π*j*x), mul_assoc, ← div_eq_mul_inv x]

theorem increment (hs : 0 < s) (hx : x ∈ Set.Icc (0:ℝ) s) :
    HasSum (fun j : ℤ => (2 - 2*Real.cos (2*π*j*x/s)) / (2*π*j/s)^2 / s)
      (x*(s-x)/s) := by
  have ht : x/s ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hx.1 hs.le, (div_le_one hs).mpr hx.2⟩
  have h := (zero ht).mul_left s
  rw [show s * (x / s * (1-x/s)) = x*(s-x)/s by field_simp] at h
  refine h.congr_fun fun j => ?_
  simpa only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_div_assoc] using
    summand hs (2 - 2*Real.cos (2*π*j*x/s)) (2*π*j) 0

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Green
end
