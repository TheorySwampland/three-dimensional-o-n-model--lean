module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Norm
import Mathlib.Tactic.Linarith

/-! Track the powers of a common size bound used by
the moment estimates in a finite comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

/-- H bounds polynomial costs of the finite windows. The desired
comparison error is E, and reserve is the extra moment order for clipping. -/
structure Precision where
  H : ℝ
  E : ℝ
  reserve : ℕ
  large : 256 ≤ H
  positive : 0 < E
  small : E ≤ 1
  tail : 1 ≤ H^reserve * E

namespace Precision

variable (P : Precision) {i j n : ℕ} {x y : ℝ}

def err (i : ℕ) := P.H^i*P.E

theorem one : 1 ≤ P.H := le_trans (by norm_num) P.large
theorem pos : 0 < P.H := zero_lt_one.trans_le P.one
theorem pow_pos (n : ℕ) : 0 < P.H^n := _root_.pow_pos P.pos _
theorem pow_one_le (n : ℕ) : 1 ≤ P.H^n := one_le_pow₀ P.one
theorem pow_mono (hi : i ≤ j) : P.H^i ≤ P.H^j := pow_le_pow_right₀ P.one hi
theorem err_nonneg (i : ℕ) : 0 ≤ P.err i := mul_nonneg (P.pow_pos i).le P.positive.le
theorem err_mono (hi : i ≤ j) : P.err i ≤ P.err j :=
  mul_le_mul_of_nonneg_right (P.pow_mono hi) P.positive.le
theorem err_zero : P.err 0 = P.E := by rw [err,pow_zero,one_mul]
theorem err_le (i : ℕ) : P.err i ≤ P.H^i :=
  mul_le_of_le_one_right (P.pow_pos _).le P.small
theorem err_mul (i j : ℕ) : P.H^i * P.err j = P.err (i+j) := by
  rw [err,err,pow_add,mul_assoc]
theorem err_next (i : ℕ) : P.H * P.err i = P.err (i+1) := by
  rw [err,err,pow_succ',mul_assoc]

theorem increase (hi : x ≤ 256) (n : ℕ) : x*P.H^n ≤ P.H^(n+1) := by
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (hi.trans P.large) (P.pow_pos n).le

theorem err_increase (hi : x ≤ 256) (n : ℕ) : x*P.err n ≤ P.err (n+1) := by
  rw [← P.err_next]
  exact mul_le_mul_of_nonneg_right (hi.trans P.large) (P.err_nonneg n)

theorem plus (hx : x ≤ P.H^i) (hy : y ≤ P.H^j) : x+y ≤ P.H^(max i j + 1) := by
  refine le_trans (add_le_add (hx.trans (P.pow_mono (le_max_left i j)))
    (hy.trans (P.pow_mono (le_max_right i j)))) ?_
  rw [← two_mul]
  exact P.increase (by norm_num) _

theorem abs_add (hx : |x| ≤ P.H^i) (hy : |y| ≤ P.H^j) : |x+y| ≤ P.H^(max i j+1) :=
  (abs_add_le _ _).trans (P.plus hx hy)

theorem abs_sub (hx : |x| ≤ P.H^i) (hy : |y| ≤ P.H^j) : |x-y| ≤ P.H^(max i j+1) :=
  (_root_.abs_sub _ _).trans (P.plus hx hy)

theorem err_pair {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 128) (i j : ℕ) :
    a*(P.err i + P.err j) ≤ P.err (max i j + 1) := by
  have he := add_le_add (P.err_mono (le_max_left i j)) (P.err_mono (le_max_right i j))
  rw [← two_mul] at he
  refine (mul_le_mul_of_nonneg_left he ha).trans ?_
  rw [← mul_assoc]
  exact P.err_increase (by linarith only [ha']) _

theorem err_plus (i j : ℕ) : P.err i + P.err j ≤ P.err (max i j + 1) := by
  simpa only [one_mul] using P.err_pair zero_le_one (by norm_num) i j

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
