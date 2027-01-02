module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Series.Price
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summability of the projected adjacent differences for any
magnetic exponent above one. The number of windows contributes
one power of the reciprocal mesh size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Series

open Real
open Cap.Pass (coefficient)
open Twist.Log (loss)
open Refined.Dyadic (step)

variable {a A b q l s t δ : ℝ} {m n : ℕ}

def ratio (q : ℝ) := 2 / (2:ℝ)^q

def term (q : ℝ) (n : ℕ) := ((n:ℝ)+1)^30 * ratio q ^ n

def total (q : ℝ) := ∑' n, term q (n+1)

theorem ratio_pos (q : ℝ) : 0 < ratio q := by unfold ratio; positivity

theorem ratio_lt (hq : 1 < q) : ratio q < 1 := by
  have hh := Real.rpow_lt_rpow_of_exponent_lt (one_lt_two : (1:ℝ)<2) hq
  rw [rpow_one] at hh
  exact (div_lt_one (by positivity : (0:ℝ)<2^q)).mpr hh

theorem term_pos (q : ℝ) (n : ℕ) : 0 < term q n := by
  unfold term
  have := ratio_pos q
  positivity

theorem summable (hq : 1 < q) : Summable (term q) := by
  have he : ‖ratio q‖ < 1 := by
    rw [Real.norm_of_nonneg (ratio_pos q).le]
    exact ratio_lt hq
  have hh : Summable fun n : ℕ => (n:ℝ)^30 * ratio q ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one 30 he
  refine (((summable_nat_add_iff 1).mpr hh).mul_right (ratio q)⁻¹).congr fun n => ?_
  rw [term,pow_succ (ratio q) n,Nat.cast_add,Nat.cast_one,← mul_assoc,mul_inv_cancel_right₀ (ratio_pos q).ne']

theorem total_nonneg (q : ℝ) : 0 ≤ total q :=
  tsum_nonneg fun n => (term_pos q (n+1)).le

theorem dyadic (t : ℝ) (m n : ℕ) : step t (m+n) = step t m / 2^n :=
  by rw [step,step,pow_add,div_div]

theorem decay (hq : 1 < q) (hl : 0 < l) (ht : 0 < t) (hb : 100*step t m ≤ l) (n : ℕ) :
    ((100/l)*step t (m+n))^q ≤ ((2:ℝ)^q)⁻¹ ^ n := by
  have hh := Dyadic.pos ht m
  rw [dyadic,← mul_div_assoc]
  have he : 100/l*step t m ≤ 1 := by rw [div_mul_eq_mul_div]; exact (div_le_one hl).mpr hb
  refine (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right he (by positivity))
    (zero_le_one.trans hq.le)).trans_eq ?_
  rw [one_div,Real.inv_rpow (by positivity),← rpow_natCast_mul (by norm_num),
    mul_comm (n:ℝ),rpow_mul_natCast (by norm_num),inv_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Series
end
