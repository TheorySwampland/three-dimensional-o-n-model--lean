module

public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Vertical
import Mathlib.Tactic

/-! The one-step law obeys the vertical Gaussian domination bound for any real linear layer statistic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N L : ℕ+} {β : ℝ}

def tilt (β : ℝ) (u : Source N L) (z : Layer N L × Layer N L) :=
  Real.exp (β * (reading u z.1 - reading u z.2 - price u))

theorem continuous_tilt (β : ℝ) (u : Source N L) : Continuous (tilt β u) :=
  (continuous_const.mul ((((continuous_reading u).comp continuous_fst).sub
    ((continuous_reading u).comp continuous_snd)).sub continuous_const)).rexp

theorem tilt_zero (N L : ℕ+) (β : ℝ) :
    (∫ z, tilt β 0 z ∂pair N L β 1) = 1 := by
  have := pair_probability N L β Nat.one_pos
  simp only [tilt, reading_zero, price_zero, sub_zero, mul_zero, Real.exp_zero,
    integral_const, probReal_univ, one_smul]

theorem shifted_integral (β : ℝ) (u v : Source N L) :
    ReflectionKernel.integral (law N L β) β (shifted u) (shifted v) (side β u) (side β v) =
      Vacuum.lead N L β * ∫ z, tilt β (v - u) z ∂pair N L β 1 := by
  rw [integral_pair, integral_prod _ (FixedCenter.Large.Charge.integrable_of_continuous _
    ((continuous_P N L β 1).fun_mul (continuous_tilt β (v - u)))), ← integral_const_mul,
    ReflectionKernel.integral]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun t => vertical_shift β u v s t)

theorem integral_tilt (hβ : 0 ≤ β) (u : Source N L) :
    (∫ z, tilt β u z ∂pair N L β 1) ≤ 1 := by
  have h := ReflectionKernel.polarization (law N L β) hβ (shifted 0) (shifted u)
    (side β 0) (side β u)
  simp only [shifted_integral, sub_zero, sub_self, tilt_zero, mul_one] at h
  apply le_of_mul_le_mul_left _ (Vacuum.lead_pos N L β)
  linarith only [h]

theorem gaussian (hβ : 0 ≤ β) (u : Source N L) :
    (∫ z, Real.exp (β * (reading u z.1 - reading u z.2)) ∂pair N L β 1) ≤
      Real.exp (β * price u) := by
  refine le_trans (b := Real.exp (β * price u) * ∫ z, tilt β u z ∂pair N L β 1) ?_
    (mul_le_of_le_one_right (Real.exp_pos _).le (integral_tilt hβ u))
  rw [← integral_const_mul]
  refine le_of_eq (integral_congr_ae (ae_of_all _ fun z => ?_))
  simp only [tilt, ← Real.exp_add]
  congr 1
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary
end
