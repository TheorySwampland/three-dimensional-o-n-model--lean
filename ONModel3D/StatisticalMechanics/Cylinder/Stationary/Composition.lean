module

public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Mass
import Mathlib.Tactic.Ring

/-! The Chapman–Kolmogorov identity for the stationary density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary

open MeasureTheory FixedCenter FixedCenter.Large
open scoped ENNReal ComplexConjugate

variable {N L : ℕ+} {β : ℝ} {m n : ℕ}

theorem power_add (β : ℝ) (hm : 0 < m) (hn : 0 < n) (x z : Layer N L) :
    (Spectral.power N L β (m+n) (x,z)).re =
      ∫ y, (Spectral.power N L β m (x,y)).re * (Spectral.power N L β n (y,z)).re
        ∂Vacuum.law N L := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, power_real]
  simp only [Complex.ofReal_mul, power_real]
  unfold Spectral.power
  rw [← Large.Cylinder.comp_apply, Large.Cylinder.comp_power,
    show m - 1 + (n - 1) + 1 = m + n - 1 by omega]

theorem P_add (β : ℝ) (hm : 0 < m) (hn : 0 < n) (x z : Layer N L) :
    P N L β (m+n) x z = ∫ y, P N L β m x y * P N L β n y z ∂law N L β := by
  apply mul_right_cancel₀ (mul_pos (mul_pos (pow_pos (Vacuum.lead_pos N L β) (m+n))
    (wave_pos β x)) (wave_pos β z)).ne'
  rw [P_eq, power_add β hm hn, integral_law_real, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← P_eq, ← P_eq, pow_add]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary
end
