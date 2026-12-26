module

public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Prism
import Mathlib.Tactic

/-! Summing the block displacement bounds up to the first scale larger than half the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical

open MeasureTheory Finset
open scoped InnerProductSpace

def budget (r l x f : ℝ) := (4 + 2*r) / √x + ((r+1)*l - x)*f

variable {r l x f : ℝ}

theorem root_cube (hx : 0 < x) : √((x^3)⁻¹) = (x * √x)⁻¹ := by
  rw [Real.sqrt_inv, pow_succ, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]

theorem last_budget (hr : 0 ≤ r) (hx : 0 < x) (hl : x ≤ l) (hd : l ≤ 2*x)
    (hf : 0 ≤ f) : r*l * (√((x^3)⁻¹) + f) ≤ budget r l x f := by
  rw [root_cube hx, budget, mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by linarith) hf)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hd hr]

theorem next_budget (hr : 0 ≤ r) (hx : 0 < x) :
    x * (√((x^3)⁻¹) + f) + budget r l (2*x) f ≤ budget r l x f := by
  have h4 : 4 ≤ 3 * Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have h : x * (x * √x)⁻¹ + (4 + 2*r) / √(2*x) ≤ (4 + 2*r) / √x := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ Real.sqrt 2 by linarith) hr]
  rw [root_cube hx, budget, budget]
  linarith only [h]

theorem budget_le (hx : 0 ≤ x) (hf : 0 ≤ f) :
    budget r l x f ≤ (4 + 2*r) / √x + (r+1)*(l*f) := by
  rw [budget, sub_mul, mul_assoc (r+1)]
  exact add_le_add le_rfl (sub_le_self _ (mul_nonneg hx hf))


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical
end
