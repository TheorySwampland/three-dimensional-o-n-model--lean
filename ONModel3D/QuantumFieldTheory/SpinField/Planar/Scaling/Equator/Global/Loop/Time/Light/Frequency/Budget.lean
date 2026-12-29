module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Window
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exponential bounds for Taylor truncation and the distant endpoint spectrum -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Filter Complex Metric Set
open scoped Topology

theorem remainder_bound (m : ℕ) :
    6 * ((mass+1)*Real.exp (9*m)) * (5/6)^(100*m+1) ≤
      6*(mass+1)*Real.exp (-m) := by
  have hp := mass_pos
  have h : (5:ℝ)/6 ≤ Real.exp (-1/6) := by linarith only [Real.add_one_le_exp (-1/6)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h (100*m+1))
    (by positivity : 0 ≤ 6 * ((mass+1)*Real.exp (9*m)))).trans ?_
  rw [← Real.exp_natCast_mul,← mul_assoc 6,mul_assoc (6*(mass+1)),← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) m]

theorem growth_bound (m : ℕ) :
    (mass+1)*Real.exp (9*m)*4^(100*m+1) ≤ 4*(mass+1)*Real.exp (309*m) := by
  have hp := mass_pos
  have h : (4:ℝ) ≤ Real.exp 3 := by linarith only [Real.add_one_le_exp 3]
  rw [pow_succ,mul_comm _ 4,← mul_assoc _ 4,mul_comm _ 4,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h (100*m))
    (by positivity : 0 ≤ 4*(mass+1)*Real.exp (9*m))).trans ?_
  rw [← Real.exp_natCast_mul,mul_assoc,← Real.exp_add]
  push_cast
  exact le_of_eq (by ring_nf)

theorem damped_growth {m L : ℕ} (hL : 1400*m ≤ L) :
    (3/4)^(L-100*m) * (4*(mass+1)*Real.exp (309*m)) ≤
      4*(mass+1)*Real.exp (-m) := by
  have hp := mass_pos
  have h : (3:ℝ)/4 ≤ Real.exp (-1/4) := by linarith only [Real.add_one_le_exp (-1/4)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h (L-100*m))
    (by positivity : 0 ≤ 4*(mass+1)*Real.exp (309*m))).trans ?_
  rw [← Real.exp_natCast_mul,mul_left_comm,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [Nat.cast_sub (by omega : 100*m ≤ L)]
  push_cast
  have hl : (1400:ℝ)*m ≤ L := by exact_mod_cast hL
  linarith only [hl,Nat.cast_nonneg (α := ℝ) m]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
