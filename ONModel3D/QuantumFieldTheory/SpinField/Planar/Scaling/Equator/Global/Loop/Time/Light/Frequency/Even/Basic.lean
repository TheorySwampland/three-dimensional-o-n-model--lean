module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # An even entire peak with an integrable real tail -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open scoped Topology

def peak (z : ℂ) : ℂ := if z = 0 then 1 else (Complex.sin z / z)^2

@[simp] theorem peak_zero : peak 0 = 1 := by simp [peak]

theorem peak_of_ne {z : ℂ} (hz : z ≠ 0) : peak z = (Complex.sin z / z)^2 := by
  simp only [peak, ite_eq_right hz]

@[simp] theorem peak_neg (z : ℂ) : peak (-z) = peak z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [peak_of_ne hz, peak_of_ne (neg_ne_zero.mpr hz), Complex.sin_neg, neg_div_neg_eq]

private theorem peak_eq_dslope : peak = fun z => (dslope Complex.sin 0 z)^2 := by
  funext z
  by_cases hz : z = 0
  · simp [hz, dslope_same]
  · simp [peak_of_ne hz, dslope_of_ne _ hz, slope_def_field]

theorem peak_entire : Differentiable ℂ peak := by
  rw [peak_eq_dslope]
  have hd : Differentiable ℂ (dslope Complex.sin 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope
      (show Set.univ ∈ 𝓝 (0 : ℂ) from Filter.univ_mem)).mpr
      Complex.differentiable_sin.differentiableOn)
  exact hd.pow 2

private theorem peak_ofReal (x : ℝ) : peak (x : ℂ) = ((Real.sinc x)^2 : ℝ) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [peak_of_ne (Complex.ofReal_ne_zero.mpr hx), Real.sinc_of_ne_zero hx,
      Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_sin]

theorem peak_nonneg (x : ℝ) : 0 ≤ (peak x).re := by
  rw [peak_ofReal, Complex.ofReal_re]
  exact sq_nonneg _

theorem peak_real (x : ℝ) : (peak x).im = 0 := by
  rw [peak_ofReal, Complex.ofReal_im]

theorem peak_tail (x : ℝ) (hx : 0 < x) : ‖peak x‖ ≤ (x^2)⁻¹ := by
  rw [peak_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    Real.sinc_of_ne_zero hx.ne', div_pow]
  have hs : Real.sin x ^ 2 ≤ 1 := calc
    _ = |Real.sin x| ^ 2 := (sq_abs _).symm
    _ ≤ (1 : ℝ)^2 := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2
    _ = _ := one_pow _
  exact (div_le_div_of_nonneg_right hs (sq_nonneg x)).trans_eq (one_div _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
