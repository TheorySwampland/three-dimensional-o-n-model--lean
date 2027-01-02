module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Packet.Scale
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! With duration w times the square of the eighth root y,
the repeated sweep costs at most a multiple of y squared and
the two endpoint corrections cost a multiple of y. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Vacuum

open Real Set
open scoped ENNReal

variable {u d t y w C B ε η : ℝ}

theorem thick (hy : 0 < y) (hη : 0 < η) (hl : η ≤ y) (hC : 0 ≤ C) (u : ℝ) :
    C * Log.loss u 30 * (y^8)^(-(2:ℝ)) ≤ C/η^17 * Log.loss u 30 * y := by
  have h₀ : 0 ≤ C * Log.loss u 30 := by unfold Log.loss; positivity
  rw [Real.rpow_neg (by positivity : (0:ℝ) ≤ y^8),Real.rpow_two]
  calc
    _ ≤ C * Log.loss u 30 * (y/η^17) := by
      refine mul_le_mul_of_nonneg_left ?_ h₀
      rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
      exact (one_mul _).trans_le ((pow_le_pow_left₀ hη.le hl 17).trans_eq (by ring))
    _ = _ := by ring

theorem tip (hw : 0 < w) (hy : 0 < y) (hB : 0 ≤ B) :
    B * (1000*(w*y^2)/w)^((1:ℝ)/2) ≤ 32*B*y := by
  rw [← Real.sqrt_eq_rpow]
  have hl : √(1000*(w*y^2)/w) ≤ 32*y := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,(div_le_iff₀ hw).mpr (by nlinarith only [mul_nonneg hw.le (sq_nonneg y)])⟩
  exact (mul_le_mul_of_nonneg_left hl hB).trans_eq (by ring)

theorem middle (hw : 0 < w) (hy : y ∈ Ioc (0:ℝ) 1)
    (hu : u ≤ w*y^8) (hC : 0 ≤ C) :
    16*u/(w*y^2) * (C * Log.loss u 30 * (w/(w*y^2))^2) ≤
      16*C * Log.loss u 30 * y := by
  have hy' := hy.1
  have h₀ : 0 ≤ C * Log.loss u 30 := by unfold Log.loss; positivity
  calc
    _ ≤ 16*(w*y^8)/(w*y^2) * (C * Log.loss u 30 * (w/(w*y^2))^2) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu (by norm_num)) (by positivity)) (by positivity)
    _ = 16*C * Log.loss u 30 * y^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right hy'.le hy.2)
      (by rw [mul_assoc]; exact mul_nonneg (by norm_num) h₀)

theorem combined (hw : 0 < w) (hy : y ∈ Ioc (0:ℝ) 1) (hu : u ≤ w*y^8) (hp : 0 < u)
    (hC : 0 ≤ C) (hB : 0 ≤ B) :
    ENNReal.ofReal (16*u/(w*y^2)) * ENNReal.ofReal (C*Log.loss u 30*(w/(w*y^2))^2) +
      (ENNReal.ofReal (B * (1000*(w*y^2)/w)^((1:ℝ)/2)) +
        ENNReal.ofReal (B * (1000*(w*y^2)/w)^((1:ℝ)/2))) ≤
      ENNReal.ofReal ((16*C+64*B)*Log.loss u 30*y) := by
  have h₀ : 1 ≤ Log.loss u 30 := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  have hl := zero_le_one.trans h₀
  have hh := hy.1
  rw [← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have ht := tip hw hh hB
  have hb := le_mul_of_one_le_right (show 0 ≤ B*y by positivity) h₀
  exact ENNReal.ofReal_le_ofReal (by linarith only [ht,hb,middle hw hy hu hC])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Vacuum
end
