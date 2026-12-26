module

public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Action
import Mathlib.Tactic.Ring

/-! The normalized transition density integrates to one against the stationary law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary

open MeasureTheory FixedCenter FixedCenter.Large
open scoped ENNReal ComplexConjugate

variable {N L : ℕ+} {β : ℝ} {m n : ℕ}

theorem P_weight (β : ℝ) (m : ℕ) (x y : Layer N L) :
    wave N L β y ^ 2 * P N L β m x y =
      (Spectral.power N L β m (x,y)).re * wave N L β y /
        (Vacuum.lead N L β ^ m * wave N L β x) := by
  rw [← P_eq, eq_div_iff (mul_pos (pow_pos (Vacuum.lead_pos N L β) m) (wave_pos β x)).ne']
  ring

theorem integral_P (N L : ℕ+) (β : ℝ) (hm : 0 < m) (x : Layer N L) :
    (∫ y, P N L β m x y ∂law N L β) = 1 := by
  rw [integral_law_real]
  simp only [P_weight, integral_div, power_wave β hm]
  exact div_self (mul_pos (pow_pos (Vacuum.lead_pos N L β) m) (wave_pos β x)).ne'

theorem integral_P_left (N L : ℕ+) (β : ℝ) (hm : 0 < m) (y : Layer N L) :
    (∫ x, P N L β m x y ∂law N L β) = 1 := by
  simp_rw [P_symm β m y]
  exact integral_P N L β hm y

theorem lintegral_P (N L : ℕ+) (β : ℝ) (hm : 0 < m) (x : Layer N L) :
    (∫⁻ y, ENNReal.ofReal (P N L β m x y) ∂law N L β) = 1 := by
  have hc : Continuous (P N L β m x) :=
    (continuous_P N L β m).comp (Continuous.prodMk_right x)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Charge.integrable_of_continuous _ hc) (ae_of_all _ fun y => P_nonneg N L β m x y),
    integral_P N L β hm, ENNReal.ofReal_one]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary
end
