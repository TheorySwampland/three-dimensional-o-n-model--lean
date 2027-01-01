module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Collar.Time
import Mathlib.Tactic.Linarith

/-! One bound for the inverse radius controls the inward and
outward allowances simultaneously, including every intermediate
radius in the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone.Probe

open Real (exp)

open Set
open Boost.Collar (gap positive small)

variable {K r : ℝ}

theorem margin (hK : 0 ≤ K) (hr : r ∈ Ioc (0:ℝ) 1)
    (ha : r⁻¹ ≤ 1 + gap K) : 0 < 1-gap K ∧ 1-gap K ≤ r := by
  have he := mul_le_mul_of_nonneg_left ha hr.1.le
  rw [mul_inv_cancel₀ hr.1.ne'] at he
  refine ⟨by linarith only [Boost.Collar.small hK],?_⟩
  linarith only [he,mul_le_mul_of_nonneg_right hr.2 (positive K).le]

theorem product (hr : r ∈ Ioc (0:ℝ) 1) : r*r ∈ Ioc (0:ℝ) 1 :=
  ⟨mul_pos hr.1 hr.1,(mul_le_of_le_one_right hr.1.le hr.2).trans hr.2⟩

theorem smaller (hr : r ∈ Ioc (0:ℝ) 1) (ha : (r*r)⁻¹ ≤ 1+gap K) :
    r⁻¹ ≤ 1+gap K := by
  refine le_trans ?_ ha
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (mul_pos hr.1 hr.1) (mul_le_of_le_one_right hr.1.le hr.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone.Probe
end
