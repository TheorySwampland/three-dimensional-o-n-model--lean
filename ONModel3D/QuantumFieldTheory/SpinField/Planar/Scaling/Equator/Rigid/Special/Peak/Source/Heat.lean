module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Middle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sixth-power two-point function bounds the norm of a
forward secant at the unit plane using its middle reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

private theorem cube_decrease {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a ^ 3)⁻¹ - (b ^ 3)⁻¹ ≤ 3 * (b - a) := by
  have ha' := zero_lt_one.trans_le ha
  have hb' := ha'.trans_le hab
  have h : a⁻¹ - b⁻¹ ≤ b - a := by
    calc
      _ = (b - a) / (a * b) := by field_simp
      _ ≤ _ := div_le_self (sub_nonneg.mpr hab) (one_le_mul_of_one_le_of_one_le ha (ha.trans hab))
  have hu := inv_le_one_of_one_le₀ ha
  have hv := inv_le_one_of_one_le₀ (ha.trans hab)
  have hs : a⁻¹ ^ 2 + a⁻¹ * b⁻¹ + b⁻¹ ^ 2 ≤ 3 := by
    linarith only [pow_le_one₀ (inv_nonneg.mpr ha'.le) hu (n := 2),
      pow_le_one₀ (inv_nonneg.mpr hb'.le) hv (n := 2),
      (mul_le_of_le_one_right (inv_nonneg.mpr ha'.le) hv).trans hu]
  rw [← inv_pow, ← inv_pow, show a⁻¹ ^ 3 - b⁻¹ ^ 3 =
    (a⁻¹ ^ 2 + a⁻¹ * b⁻¹ + b⁻¹ ^ 2) * (a⁻¹ - b⁻¹) by ring]
  exact mul_le_mul hs h (sub_nonneg.mpr (inv_anti₀ ha' hab)) (by norm_num)

private theorem sixth_difference {δ : ℝ} (hd : 0 ≤ δ) :
    1 - 2 * (((1 + δ / 2) ^ 3)⁻¹) ^ 2 + (((1 + δ) ^ 3)⁻¹) ^ 2 ≤ (4 * δ) ^ 2 := by
  have ha : 1 ≤ 1 + δ := le_add_of_nonneg_right hd
  have h₁ : 1 - ((1 + δ) ^ 3)⁻¹ ≤ 3 * δ := by
    simpa using cube_decrease (a := 1) le_rfl ha
  have h₂ : 0 ≤ 1 - ((1 + δ) ^ 3)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ ha))
  have he : ((1 + δ / 2) ^ 2) ^ 3 = ((1 + δ / 2) ^ 3) ^ 2 := by ring
  have h₃ := cube_decrease ha (b := (1 + δ / 2) ^ 2) (by nlinarith only [sq_nonneg δ])
  rw [he, ← inv_pow _ 2] at h₃
  linarith only [pow_le_pow_left₀ h₂ h₁ 2, h₃, sq_nonneg δ]

theorem secant_norm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x y z : H} {δ : ℝ} (hd : 0 < δ)
    (hm : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ‖z‖ ^ 2 + ‖y‖ ^ 2)
    (hy : ‖y‖ = ((1 + δ) ^ 3)⁻¹ * ‖x‖) (hz : ‖z‖ = ((1 + δ / 2) ^ 3)⁻¹ * ‖x‖) :
    ‖δ⁻¹ • (x - y)‖ ≤ 4 * ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd).le, inv_mul_le_iff₀ hd]
  apply le_of_sq_le_sq _ (by positivity)
  rw [hm, hy, hz]
  convert mul_le_mul_of_nonneg_right (sixth_difference hd.le) (sq_nonneg ‖x‖)
    using 1 <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
