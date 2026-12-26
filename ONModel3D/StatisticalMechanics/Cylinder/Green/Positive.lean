module

public import ONModel3D.StatisticalMechanics.Cylinder.Green.Integral
import Mathlib.Tactic

/-! Absolute convergence of the Fourier series follows from the
untwisted Matsubara identity. Pointwise inversion retains arbitrary
time separation in the fundamental interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Green

open MeasureTheory Real
open Complex (I)

variable {s x ω : ℝ} {r R M : ℕ}

theorem coefficient_summable (hs : 0 < s) :
    Summable (fourierCoeff (periodic s)) := by
  have ht := (Shape.matsubara_real one_pos (sq_pos_of_pos hs)).mul_left (scale s)
  exact (Complex.hasSum_ofReal.mpr ht).summable.congr fun j => (coefficient hs j).symm

theorem positive (hs : 0 < s) (hx : x ∈ Set.Ico (0:ℝ) 1) :
    HasSum (fun j : ℤ => Real.cos (2*π*j*x) / ((2*π*j)^2 + s^2))
      ((Real.exp (-s*x) + Real.exp (-s*(1-x))) / scale s) := by
  have h := Complex.hasSum_re
    (has_pointwise_sum_fourier_series_of_summable (coefficient_summable hs) x)
  rw [periodic_apply s hx, profile_re] at h
  refine (h.div_const (scale s)).congr_fun fun j => ?_
  rw [coefficient hs, smul_eq_mul, Complex.re_ofReal_mul, fourier_re, Shape.pole, div_one]
  have ht := (scale_pos hs).ne'
  rw [mul_assoc (scale s), mul_div_cancel_left₀ _ ht]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Green
end
