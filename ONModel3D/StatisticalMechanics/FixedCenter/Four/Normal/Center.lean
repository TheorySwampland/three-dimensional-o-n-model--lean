module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal.Dot

/-! Gaussian subdivision of one bond, with either endpoint carrying
the whole tilt. This is response/trace.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal

open MeasureTheory ProbabilityTheory PhaseDiagram
open scoped ComplexConjugate ENNReal NNReal

variable {v s β : ℝ}

theorem center_eq (β a : ℝ) (A D C : ℂ) :
    center β a A D C =
      Complex.exp ((forward 0 A + forward a D) * C +
          (backward 0 A + backward a D) * conj C) /
        Complex.exp ((β * (‖A‖^2 + ‖D‖^2) / 2 : ℝ) : ℂ) := by
  rw [center, Complex.exp_sub, linear, linear]
  congr 2
  ring

theorem center_exponent (β a : ℝ) (A D : ℂ) :
    2 * (β:ℂ) * (forward 0 A + forward a D) * (backward 0 A + backward a D) -
      ((β * (‖A‖^2 + ‖D‖^2)/2 : ℝ) : ℂ) = (β:ℂ) * dot a A D := by
  push_cast
  linear_combination (β:ℂ)/2 * diagonal 0 A + (β:ℂ)/2 * diagonal a D + (β:ℂ) * mixed a A D

theorem integrable_center (β a : ℝ) (A D : ℂ) :
    Integrable (center β a A D) (gauss β 0) := by
  rw [show center β a A D = _ from funext (center_eq β a A D)]
  exact (integrable_mgf β _ _).div_const _

theorem integral_center (hβ : 0 ≤ β) (a : ℝ) (A D : ℂ) :
    (∫ C, center β a A D C ∂gauss β 0) = Complex.exp ((β:ℂ) * dot a A D) := by
  simp only [center_eq]
  rw [integral_div, integral_mgf hβ, ← Complex.exp_sub, center_exponent]

theorem center_left (β a : ℝ) (A D C : ℂ) :
    center β (-a) D A C =
      Complex.exp (dot a A C + dot 0 C D - ((β * (‖A‖^2 + ‖D‖^2)/2 : ℝ) : ℂ)) := by
  rw [center, dot_neg, add_comm (dot 0 C D), add_comm (‖D‖^2)]

theorem integral_center_left (hβ : 0 ≤ β) (a : ℝ) (A D : ℂ) :
    (∫ C, center β (-a) D A C ∂gauss β 0) = Complex.exp ((β:ℂ) * dot a A D) := by
  rw [integral_center hβ, dot_neg]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal
end
