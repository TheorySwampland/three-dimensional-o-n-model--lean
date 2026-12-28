module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Majorant
import Mathlib.Tactic

/-! Interpolating the pointwise spectral error with the inverse-square bound leaves the summable power 7/2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {N L : ℕ+} {β ρ m δ t : ℝ} {r : ℕ} {k : Frequency}

theorem interpolate {x y C u : ℝ} (hc : 0 ≤ C) (hu : 0 < u)
    (hd : |x - y| ≤ C / u^4) (hs : |x| + |y| ≤ C / height k ^ 2) :
    |x^2 - y^2| ≤ C^2/u * majorant k := by
  have hh := height_pos k
  have hm := (abs_sub x y).trans hs
  have hp := (abs_add_le x y).trans hs
  have hw := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hp 4)
    (mul_le_mul hd (pow_le_pow_left₀ (abs_nonneg _) hm 3)
      (pow_nonneg (abs_nonneg _) _) (by positivity)) (by positivity) (by positivity)
  refine (pow_le_pow_iff_left₀ (abs_nonneg _) (mul_nonneg (by positivity)
    (majorant_nonneg _)) (by decide : 4 ≠ 0)).mp ?_
  rw [sq_sub_sq, abs_mul, mul_pow]
  refine le_trans (le_of_eq ?_) (hw.trans_eq ?_)
  · ring
  simp only [majorant, mul_pow, div_pow]
  rw [show Real.sqrt (height k)^4 =
    height k ^ 2 by rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt hh.le]]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
