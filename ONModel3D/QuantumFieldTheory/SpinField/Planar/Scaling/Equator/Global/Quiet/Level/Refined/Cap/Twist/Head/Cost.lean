module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Head.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dyadic.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a fixed fraction of dyadic spacing the logarithmic loss and inverse area have a geometric majorant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head


open Filter Set
variable {d C t : ℝ}

open Real (log)

theorem cost_le (hC : 0 ≤ C) (hd : 0 < d) (hd' : d ≤ 1) :
    cost C d ≤ C * (1/d)^32 := by
  have hh : 1 + |log d| ≤ 1/d := by
    rw [abs_of_nonpos (Real.log_nonpos hd.le hd'),one_div]
    have hv := Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
    rw [Real.log_inv] at hv
    linarith only [hv]
  rw [cost,Log.loss,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 30)
    (sq_nonneg _)).trans_eq (pow_add _ 2 30).symm

theorem geometric (hC : 0 ≤ C) (ht : 0 < t) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ n : ℕ, 1 ≤ n → Dyadic.step t n ≤ 1 →
      6 * cost C (Dyadic.step t n) + 14 ≤ Z^n := by
  let A := C * (1/t)^32
  let B := (2:ℝ)^32
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 1 ≤ B := one_le_pow₀ one_le_two
  have hh : 1 ≤ 6*A+14 := by linarith only [ha]
  refine ⟨(6*A+14)*B,one_le_mul_of_one_le_of_one_le hh hb,fun n hn hd => ?_⟩
  have hw : C * (1 / Dyadic.step t n)^32 = A * B^n := by
    unfold A B
    rw [Dyadic.step,one_div,inv_div,← mul_one_div _ t,mul_pow,
      ← pow_mul,← pow_mul,mul_comm n 32]
    ring
  have he := (cost_le hC (Dyadic.pos ht n) hd).trans_eq hw
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show 6*A+14 ≤ (6*A+14)^n by simpa using pow_le_pow_right₀ hh hn)
      (pow_nonneg (zero_le_one.trans hb) n))
  linarith only [he,one_le_pow₀ (n := n) hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head
end
