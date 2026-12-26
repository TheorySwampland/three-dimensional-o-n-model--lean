module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar.Drift

/-! Gaussian weights in radial variables and angle increments.
Each adjacent pair gives the product of its radii divided by the time
step. The drift appears only in the endpoint factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar

open Finset MeasureTheory PhaseDiagram
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {Δ : ℝ} {D : ℂ}

theorem norm_points (T : Fin m → ℝ) (ω : Fin m → Circle) (j : Fin m) :
    ‖points T ω j‖ = |T j| := by simp [points]

theorem norm_points_of_nonneg {T : Fin m → ℝ} (hT : 0 ≤ T) (ω : Fin m → Circle) (j : Fin m) :
    ‖points T ω j‖ = T j := (norm_points T ω j).trans (abs_of_nonneg (hT j))

theorem increment_eq (T : Fin m → ℝ) (ω : Fin m → Circle) (j : Fin m) :
    increment (points T ω) j =
      ((T j : ℂ) * ω j - ↑(prev T j)) * (prev (phase ω) j : Circle) := by
  rw [increment, prev_points, points, phase_eq, Circle.coe_mul]
  ring

private theorem adjacent (x y : ℝ) (u : Circle) :
    ‖(x:ℂ) * u - y‖^2 = x^2 + y^2 - 2 * x * y * XY.re u := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_ofReal, map_mul,
    Complex.normSq_ofReal, Complex.normSq_eq_norm_sq (u:ℂ), Circle.norm_coe]
  simp only [XY.re, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem increment_sq (T : Fin m → ℝ) (ω : Fin m → Circle) (j : Fin m) :
    ‖increment (points T ω) j‖^2 =
      T j ^ 2 + prev T j ^ 2 - 2 * T j * prev T j * XY.re (ω j) := by
  rw [increment_eq, norm_mul, Circle.norm_coe, mul_one, adjacent]

theorem pdf_increment (hΔ : 0 < Δ) (T : Fin m → ℝ) (ω : Fin m → Circle) (j : Fin m) :
    Normal.pdf Δ 0 (increment (points T ω) j) =
      ((2 * Real.pi * Δ)⁻¹ * Real.exp (-(T j ^ 2 + prev T j ^ 2) / (2 * Δ))) *
        Real.exp (rate Δ T j * XY.re (ω j)) := by
  rw [Normal.pdf, sub_zero, increment_sq, mul_assoc _ (Real.exp _), ← Real.exp_add, rate]
  congr 2
  field_simp
  ring

theorem density_points_zero (hΔ : 0 < Δ) (T : Fin m → ℝ) (ω : Fin m → Circle) :
    density Δ 0 (points T ω) = base Δ T * weight Δ T ω := by
  simp only [density, mul_zero, pdf_increment hΔ, prod_mul_distrib, base, weight]

theorem density_points (hΔ : 0 < Δ) (D : ℂ) (T : Fin m → ℝ) (ω : Fin m → Circle) :
    density Δ D (points T ω) =
      base Δ T * weight Δ T ω * tilt (m * Δ) D (last (points T ω)) := by
  rw [density_drift hΔ, density_points_zero hΔ]

theorem rate_nonneg (hΔ : 0 ≤ Δ) {T : Fin m → ℝ} (hT : 0 ≤ T) (j : Fin m) :
    0 ≤ rate Δ T j := by
  refine div_nonneg (mul_nonneg (hT j) ?_) hΔ
  unfold prev
  split_ifs
  · exact zero_le_one
  · exact hT _

theorem base_pos (hΔ : 0 < Δ) (T : Fin m → ℝ) : 0 < base Δ T :=
  prod_pos fun _ _ => by positivity

theorem weight_pos (Δ : ℝ) (T : Fin m → ℝ) (ω : Fin m → Circle) : 0 < weight Δ T ω :=
  prod_pos fun _ _ => Real.exp_pos _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar
end
