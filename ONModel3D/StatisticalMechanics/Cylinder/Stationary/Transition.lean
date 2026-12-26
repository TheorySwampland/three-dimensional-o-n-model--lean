module

public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Power

/-! Symmetry, positivity and normalizations of the stationary transition density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary

open MeasureTheory FixedCenter FixedCenter.Large
open scoped ENNReal ComplexConjugate

variable {N L : ℕ+} {β : ℝ} {m n : ℕ}

theorem P_pos (β : ℝ) (m : ℕ) (x y : Layer N L) : 0 < P N L β m x y :=
  div_pos (power_pos β m x y) (mul_pos
    (mul_pos (pow_pos (Vacuum.lead_pos N L β) _) (wave_pos β x)) (wave_pos β y))

theorem P_nonneg (N L : ℕ+) (β : ℝ) (m : ℕ) (x y : Layer N L) : 0 ≤ P N L β m x y :=
  (P_pos β m x y).le

theorem continuous_P (N L : ℕ+) (β : ℝ) (m : ℕ) :
    Continuous (fun z : Layer N L × Layer N L => P N L β m z.1 z.2) := by
  have h := (wave N L β).continuous
  exact (Complex.continuous_re.comp (Spectral.power N L β m).continuous).div₀
    ((continuous_const.mul (h.comp continuous_fst)).mul (h.comp continuous_snd))
    (fun z => (mul_pos (mul_pos (pow_pos (Vacuum.lead_pos N L β) m)
      (wave_pos β z.1)) (wave_pos β z.2)).ne')

theorem P_symm (β : ℝ) (m : ℕ) (x y : Layer N L) :
    P N L β m y x = P N L β m x y := by
  rw [P, P, power_symm β m x y, mul_right_comm]

theorem P_eq (β : ℝ) (m : ℕ) (x y : Layer N L) :
    P N L β m x y * (Vacuum.lead N L β ^ m * wave N L β x * wave N L β y) =
      (Spectral.power N L β m (x,y)).re :=
  div_mul_cancel₀ _ (mul_pos (mul_pos (pow_pos (Vacuum.lead_pos N L β) m)
    (wave_pos β x)) (wave_pos β y)).ne'

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary
end
