module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The inward arm pays two units of size per mark. The outward chain has two extra powers of the ratio and pays nine units per mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}

namespace Bill

variable {x y : Bill}

theorem external_pay (hB : 16 ≤ B) (n : ℕ) :
    (2*B)^n * (markPrice B^n * exp (n*9)) ≤ 1 := by
  have hb : 0 < B := by linarith only [hB]
  have hp := markPrice_pos hb
  rw [Real.exp_natCast_mul,← mul_pow,← mul_pow]
  apply pow_le_one₀ (by positivity)
  have he : exp 4 ≤ 3^4 := by
    simpa only [Real.exp_one_pow,Nat.cast_ofNat] using
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 4
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) hB 2
  rw [markPrice,mul_assoc ((B⁻¹)^3),← Real.exp_add,show (-5:ℝ)+9 = 4 by norm_num,inv_pow]
  field_simp
  linarith only [he,ht]

theorem Loss.external (hB : 16 ≤ B) (hC : 0 < C) (h : Loss k n (D+n*9) x y) :
    Paid B C (limit B C 1 D k) (2^n*B^n) x y := by
  have hb : 0 < B := by linarith only [hB]
  exact pay (by linarith only [hB]) hC zero_le_one (by positivity)
    (by rw [abs_of_pos (by positivity),one_mul,mul_pow]) h (by positivity) (external_pay hB n)

theorem Loss.internal (hB : 1 ≤ B) (hC : 0 < C) (hc : |c| ≤ M*(4*B^3)^n)
    (hM : 0 ≤ M) (h : Loss k n (D+n*2) x y) :
    Paid B C (limit B C M D k) c x y := by
  have hb := zero_lt_one.trans_le hB
  exact pay hB hC hM (by positivity) hc h (by positivity) (markPrice_pay hb n)

theorem arm_bound (hB : 1 ≤ B) (n : ℕ) :
    |2^n*B^(3*(n+1))| ≤ B^3*(4*B^3)^n := by
  have hb := zero_lt_one.trans_le hB
  rw [abs_of_pos (by positivity),pow_mul,pow_succ,mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ zero_le_two (by norm_num : (2:ℝ) ≤ 4) n) (by positivity)) ?_
  exact le_of_eq (by ring)

end Bill

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
