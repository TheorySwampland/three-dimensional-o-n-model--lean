module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Log.Depth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalize the transverse preparation scale. Moving from the
physical height to a larger sweep thickness costs no additional
logarithmic loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Packet

open Real

variable {C w u h t a c : ℝ}

def small (h : ℝ) := h/4096

def coefficient (C : ℝ) :=
  C * (256*4096:ℝ)^2 * (1 + |log 4096|)^30

theorem coefficient_pos (hC : 0 < C) : 0 < coefficient C := by
  unfold coefficient
  positivity

theorem loss (hu : 0 < u) (hl : u ≤ h) (hh : h ≤ 1) :
    Log.loss (small h) 30 ≤ (1+|log 4096|)^30 * Log.loss u 30 := by
  have hp := hu.trans_le hl
  have hv := Real.log_le_log hu hl
  have hn : log h ≤ 0 := Real.log_nonpos hp.le hh
  rw [Log.loss,Log.loss,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [small,log_div hp.ne' (by norm_num)]
  have ht := abs_sub (log h) (log 4096)
  rw [abs_of_nonpos hn] at ht
  linarith only [ht,hv,neg_le_abs (log u),mul_nonneg (abs_nonneg (log u))
    (abs_nonneg (log 4096))]

theorem cost (hu : 0 < u) (hl : u ≤ h) (hh : h ≤ 1)
    (hw : 0 ≤ a) (hr : a ≤ 256*w) (hC : 0 ≤ C) :
    C * (a/small h)^2 * Log.loss (small h) 30 ≤
      coefficient C * Log.loss u 30 * (w/h)^2 := by
  have hp := hu.trans_le hl
  have hv : 0 < small h := by unfold small; positivity
  have he := pow_le_pow_left₀ (div_nonneg hw hv.le)
    (div_le_div_of_nonneg_right hr hv.le) 2
  have hm : 0 ≤ Log.loss (small h) 30 := by unfold Log.loss; positivity
  refine (mul_le_mul (mul_le_mul_of_nonneg_left he hC) (loss hu hl hh) hm (by positivity)).trans_eq ?_
  rw [small,div_div_eq_mul_div,coefficient]
  ring

theorem relative (hu : 0 < u) (hw : 0 < w) (ht : 0 < t) (h : c * w * t / 2 < u)
    (hc : 0 < c) (hC : 0 ≤ C) :
    C * Log.loss u 30 * (w/u)^2 ≤
      (C*(2/c)^2) * Log.loss u 30 * t^(-(2:ℝ)) := by
  have hd : w/u ≤ (2/c)/t := by
    rw [div_div,div_le_div_iff₀ hu (mul_pos hc ht)]
    linarith only [h]
  have hl : 0 ≤ C * Log.loss u 30 := by unfold Log.loss; positivity
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2) hl).trans_eq ?_
  rw [Real.rpow_neg ht.le,Real.rpow_two,div_pow (2/c)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Packet
end
