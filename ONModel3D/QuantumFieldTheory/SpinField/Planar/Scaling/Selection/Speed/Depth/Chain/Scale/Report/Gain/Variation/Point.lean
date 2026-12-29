module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Tail
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Linearize a likelihood against a test with a fixed dual moment.
Only the high moment tail needs the pointwise cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation

open Real Finset

variable {r h x y M : ℝ} {k J : ℕ}

private theorem scaled (hr : (k:ℝ).HolderConjugate r) (hJ : k ≤ J) (hh : 0 < h) :
    |x|^2 * |y| ≤ h^2 * (|y|^r + 1 + ((1+exp x)*|x|^(2*J)) / h^(2*J)) := by
  let z := (|x|/h)^2
  have hz : 0 ≤ z := sq_nonneg _
  have hz' : z^k ≤ 1 + z^J := by
    rcases le_total z 1 with hu | hu
    · exact (pow_le_one₀ hz hu).trans (le_add_of_nonneg_right (pow_nonneg hz _))
    exact (pow_le_pow_right₀ hu hJ).trans (le_add_of_nonneg_left one_pos.le)
  have h₁ := young_inequality_of_nonneg hz (abs_nonneg y) hr
  rw [Real.rpow_natCast] at h₁
  have h₂ : z * |y| ≤ z^k + |y|^r :=
    h₁.trans (add_le_add (div_le_self (pow_nonneg hz _) hr.lt.le)
      (div_le_self (Real.rpow_nonneg (abs_nonneg _) _) hr.symm.lt.le))
  have h₃ : z^J ≤ ((1+exp x)*|x|^(2*J)) / h^(2*J) := by
    unfold z
    rw [← pow_mul,div_pow]
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (exp_pos _).le))
      (by positivity)
  have he : |x|^2 = h^2*z := by
    unfold z
    rw [div_pow,mul_div_cancel₀ _ (pow_ne_zero _ hh.ne')]
  rw [he,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [h₂,hz',h₃]) (sq_nonneg _)

theorem point (hr : (k:ℝ).HolderConjugate r) (hJ : k ≤ J) (hh : 0 < h)
    (x : ℝ) (hy : |y| ≤ M) :
    |y*exp x - y - y*x| ≤
      12*h^2 * (|y|^r + 1 + ((1+exp x)*|x|^(2*J)) / h^(2*J)) +
      3*M*((1+exp x)*|x|^(2*J)) := by
  have hM := (abs_nonneg y).trans hy
  have he : |exp x - (1+x)| ≤ 3*((1+exp x)*|x|^2) := by
    have ht := Meet.Taylor.exponential x 1
    norm_num [sum_range_succ] at ht
    rw [sq_abs]
    exact ht
  rw [show y*exp x - y - y*x = (exp x - (1+x))*y by ring,abs_mul]
  refine (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans ?_
  rcases le_total |x| 1 with hx | hx
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have he' := (exp_le_exp.mpr ((le_abs_self x).trans hx)).trans
      (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286:ℝ) ≤ 3))
    calc
      _ = (3*(1+exp x)) * (|x|^2*|y|) := by ring
      _ ≤ 12 * (h^2 * (|y|^r + 1 + ((1+exp x)*|x|^(2*J)) / h^(2*J))) :=
        mul_le_mul (by linarith only [he']) (scaled hr hJ hh) (by positivity) (by norm_num)
      _ = _ := (mul_assoc _ _ _).symm
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have hk : 1 < k := by exact_mod_cast hr.lt
  have ht : |x|^2 ≤ |x|^(2*J) := pow_le_pow_right₀ hx (by omega)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ 1+exp x)) (by norm_num : (0:ℝ) ≤ 3)) hy (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation
