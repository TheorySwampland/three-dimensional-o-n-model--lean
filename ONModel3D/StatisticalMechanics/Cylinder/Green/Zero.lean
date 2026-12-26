module

public import ONModel3D.StatisticalMechanics.Cylinder.Green.Mode
import Mathlib.Tactic

/-! At zero mass the constant mode cancels in the increment. The
remaining series is the Fourier expansion of the second Bernoulli
polynomial with its value at the origin subtracted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Green

open MeasureTheory Real
open Complex (I)

variable {s x ω : ℝ} {r R M : ℕ}

theorem bernoulli (hx : x ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun j : ℤ => 1 / (j:ℝ)^2 * Real.cos (2*π*j*x))
      (2*π^2 * (x^2 - x + 6⁻¹)) := by
  have h := Complex.hasSum_re (hasSum_one_div_pow_mul_fourier_mul_bernoulliFun le_rfl hx)
  rw [bernoulliFun_two] at h
  have he : -(2 * (π:ℂ) * I)^2 / ((Nat.factorial 2 : ℕ) : ℂ) = (↑(2*π^2:ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    norm_num
    ring
  rw [he, Complex.re_ofReal_mul, Complex.ofReal_re] at h
  refine h.congr_fun fun j => ?_
  rw [← fourier_re, ← Complex.re_ofReal_mul]
  push_cast
  rfl

theorem zero (hx : x ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun j : ℤ => (2-2*Real.cos (2*π*j*x))/(2*π*j)^2) (x*(1-x)) := by
  have h := ((bernoulli (Set.left_mem_Icc.mpr zero_le_one)).sub (bernoulli hx)).mul_left
    (2/(2*π)^2)
  have he : 2/(2*π)^2 * (2*π^2 * (0^2-0+6⁻¹) - 2*π^2 * (x^2-x+6⁻¹)) = x*(1-x) := by
    field_simp
    ring
  rw [he] at h
  refine h.congr_fun fun j => ?_
  simp only [mul_zero, Real.cos_zero, mul_pow, div_eq_mul_inv, mul_inv]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Green
end
