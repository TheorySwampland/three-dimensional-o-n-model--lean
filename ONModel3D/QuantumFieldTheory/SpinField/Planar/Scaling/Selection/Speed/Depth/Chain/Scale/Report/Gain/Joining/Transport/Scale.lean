module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Near
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Logarithmic boxes and the geometric costs used for the two levels of prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport

open Real (exp log)

def radius (D : ℝ) (j : ℕ) := ⌈D*(1+(j:ℝ))⌉₊
def level (b : ℝ) (j : ℕ) := (b^20)^j
def rate (b : ℝ) (m j : ℕ) := ((b^m)⁻¹)^j

variable {b d D C : ℝ} {j m n l k : ℕ}

theorem rate_pos (hb : 0 < b) (n j : ℕ) : 0 < rate b n j := by
  unfold rate
  positivity

theorem level_pos (hb : 0 < b) (j : ℕ) : 0 < level b j := by
  unfold level
  positivity

theorem rate_le (hb : 1 ≤ b) (hm : n ≤ m) (j : ℕ) : rate b m j ≤ rate b n j := by
  have h := zero_lt_one.trans_le hb
  unfold rate
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) (pow_le_pow_right₀ hb hm)) j

theorem rate_succ (hb : 1 ≤ b) (m j : ℕ) : rate b m (j+1) ≤ rate b m j := by
  have h := zero_lt_one.trans_le hb
  unfold rate
  rw [pow_succ]
  exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hb))

theorem gain_rate (hb : 1 ≤ b) (hm : m+n ≤ l) (j : ℕ) :
    (b^m)^j*rate b l j ≤ rate b n j := by
  have h := zero_lt_one.trans_le hb
  refine (mul_le_mul_of_nonneg_left (rate_le hb hm j) (by positivity)).trans_eq ?_
  unfold rate
  rw [← mul_pow,pow_add,mul_inv_rev,mul_left_comm,mul_inv_cancel₀ (by positivity : b^m ≠ 0),mul_one]

theorem rate_pow (b : ℝ) (m j k : ℕ) : rate b m j ^ k = rate b (m*k) j := by
  unfold rate
  rw [pow_right_comm ((b^m)⁻¹),inv_pow (b^m) k,pow_mul b m k]

theorem rate_root (hb : 1 ≤ b) (hC : 0 ≤ C) (hk : 0 < k) (hm : m*k ≤ n) (j : ℕ) :
    C*rate b n j ≤ ((1+C)*rate b m j)^k := by
  rw [mul_pow,rate_pow]
  exact mul_le_mul ((le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ (le_add_of_nonneg_right hC) hk.ne')) (rate_le hb hm j)
    (rate_pos (zero_lt_one.trans_le hb) _ _).le (by positivity)

theorem radius_lower (D : ℝ) (j : ℕ) : D*(1+(j:ℝ)) ≤ radius D j := Nat.le_ceil _

theorem double_radius (hD : 0 ≤ D) (j : ℕ) :
    2*radius D j ≤ radius (2*D+4) j := by
  have hu : (radius D j : ℝ) ≤ D*(1+(j:ℝ))+1 :=
    (Nat.ceil_lt_add_one (show 0 ≤ D*(1+(j:ℝ)) by positivity)).le
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hu,radius_lower (2*D+4) j,Nat.cast_nonneg (α := ℝ) j]

theorem exp_radius (hb : 0 < b) (hd : 0 < d) (hD : 0 ≤ D)
    (h : m * log b ≤ d*D) (j : ℕ) :
    exp (-(d*radius D j)) ≤ rate b m j := by
  have hu := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one : (j:ℝ) ≤ 1+j)
    hD).trans (radius_lower D j)
  have he : (j:ℝ)*log (b^m) ≤ d*radius D j := by
    rw [Real.log_pow]
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg j),mul_le_mul_of_nonneg_left hu hd.le]
  refine (Real.exp_le_exp.mpr (neg_le_neg he)).trans_eq ?_
  rw [Real.exp_neg,Real.exp_natCast_mul,Real.exp_log (by positivity : 0 < b^m),rate,inv_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end
