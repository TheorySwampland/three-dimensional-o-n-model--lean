module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Gap
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! An inverse cube truncated at a neighboring distance changes by
an integrable fourth-power profile. This estimate is uniform in the
number of previously inserted centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing

open scoped Classical

def weight (r : ℝ) := (r⁻¹)^3

def bump (c r t : ℝ) := (243 / c) * (r / (r+t)^4)

variable {a b c r t : ℝ}

theorem weight_anti (ha : 0 < a) (hab : a ≤ b) : weight b ≤ weight a :=
  pow_le_pow_left₀ (inv_nonneg.mpr (ha.trans_le hab).le) (inv_anti₀ ha hab) _

theorem bump_nonneg (hc : 0 < c) (hr : 0 < r) (ht : 0 ≤ t) : 0 ≤ bump c r t := by
  unfold bump
  positivity

private theorem loss (ha : 0 < a) (hab : a ≤ b) (h : b ≤ a+t) :
    weight a - weight b ≤ 3*t/a^4 := by
  have hb := ha.trans_le hab
  have hv : b⁻¹ ≤ a⁻¹ := inv_anti₀ ha hab
  have hi : a⁻¹-b⁻¹ ≤ t/(a*a) := by
    rw [show a⁻¹-b⁻¹ = (b-a)/(a*b) by field_simp]
    exact (div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by positivity)
      (mul_le_mul_of_nonneg_left hab ha.le)).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have h₂ : (a⁻¹)^2 + a⁻¹*b⁻¹ + (b⁻¹)^2 ≤ 3 * (a⁻¹)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hv (inv_pos.mpr ha).le,
      pow_le_pow_left₀ (inv_pos.mpr hb).le hv 2]
  calc
    _ = (a⁻¹-b⁻¹)*((a⁻¹)^2 + a⁻¹*b⁻¹ + (b⁻¹)^2) := by unfold weight; ring
    _ ≤ t/(a*a)*(3*(a⁻¹)^2) :=
      mul_le_mul hi h₂ (by positivity)
        ((sub_nonneg.mpr hv).trans hi)
    _ = _ := by field_simp

theorem increment (hc : 0 < c) (hr : 0 < r) (ht : 0 ≤ t)
    (ha : 0 < a) (hb : 0 < b) (h : b ≤ a + r/c) (hs : r+t ≤ 3*a) :
    weight a ≤ weight b + bump c r t := by
  rcases le_total b a with hba | hab
  · exact (weight_anti hb hba).trans (le_add_of_nonneg_right (bump_nonneg hc hr ht))
  refine sub_le_iff_le_add'.mp ((loss ha hab h).trans ?_)
  calc
    _ = (243/c) * (r / (3*a)^4) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hr.le (by positivity)
        (pow_le_pow_left₀ (by positivity) hs 4)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing
