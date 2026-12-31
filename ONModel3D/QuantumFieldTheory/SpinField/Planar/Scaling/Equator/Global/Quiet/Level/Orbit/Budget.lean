module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Iteration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Common choices of angular increment and discarded tip for
the short arm and the complete meridian. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Set Real

def turn : ℝ := 1/10^16
def angle (l s : ℝ) := 10^6 * (thickness s / l)
def chip (l : ℝ) := 2*(ratio*l)
def gap (s : ℝ) := thickness (16*s)/4
def radius (l : ℝ) := l/2

theorem turn_pos : 0 < turn := by norm_num [turn]
theorem gap_pos (s : ℝ) : 0 < gap s := div_pos (thickness_pos _) (by norm_num)

variable {l s C : ℝ}

namespace Scale

variable (h : Scale l s)
include h

theorem angle_pos : 0 < angle l s :=
  mul_pos (by norm_num) (div_pos (thickness_pos _) h.length.1)

theorem angle_small : angle l s ≤ turn/4 := by
  unfold angle
  have hd : thickness s/l ≤ fraction := (div_le_iff₀ h.length.1).mpr h.thin
  exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (by norm_num [fraction,turn])

theorem chip_pos : 0 < chip l := mul_pos two_pos (mul_pos ratio_pos h.length.1)

theorem chip_small : chip l ≤ 1/1000 := by
  unfold chip ratio
  have he := h.length.2
  unfold limit at he
  linarith only [he]

theorem gap_small : 10000000*gap s ≤ chip l := by
  have he := h.next.thin
  unfold gap chip
  unfold fraction at he
  linarith only [he,thickness_pos (16*s)]

theorem budget (hC : 0 ≤ C) :
    (4*angle l s/turn) * ((10^25 * log (exp 1/(gap s/4)))*C) ≤
      (10^70*C)*cost l s := by
  have he : log (exp 1/(gap s/4)) ≤ 10^21*(1+s^16) := by
    rw [gap,div_div,thickness,log_div (exp_pos _).ne' (by positivity),
      log_div (exp_pos _).ne' (by norm_num),log_exp,log_exp,mul_pow]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4*4),
      show 0 ≤ s^16 from by positivity]
  calc
    _ ≤ (4*angle l s/turn) * ((10^25 * (10^21*(1+s^16)))*C) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by norm_num)) hC)
        (div_nonneg (mul_nonneg (by norm_num) h.angle_pos.le) turn_pos.le)
    _ = 4*10^68 * (C * cost l s) := by unfold angle turn cost; ring
    _ ≤ _ := by rw [mul_assoc (10^70:ℝ)]; exact mul_le_mul_of_nonneg_right
                  (by norm_num) (mul_nonneg hC h.positive.le)

end Scale
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
