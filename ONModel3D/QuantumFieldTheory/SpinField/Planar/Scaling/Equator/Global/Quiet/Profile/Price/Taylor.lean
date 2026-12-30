module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The local exponential estimate pays one factor of the window
scale for a difference and two for the nonlinear remainder. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price

open Stress.Fixed Real Set

variable {r C : ℝ} {D : Finset Site} {a : Site → ℝ} {X Y : Observable}

theorem linear_le (hr : 0 < r) (x : ℝ) : |x| ≤ r * exp (|x|/r) := by
  rw [mul_comm,← div_le_iff₀ hr]
  exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

theorem increment_le (hr : r ∈ Ioc (0:ℝ) 1) (x : ℝ) :
    |exp x - 1| ≤ r * exp (|x|/r) := by
  rcases le_total 0 x with h | h
  · have he : exp (r * (x/r) + (1-r) * 0) ≤ r * exp (x/r) + (1-r) * exp 0 :=
      convexOn_exp.2 (mem_univ (x/r)) (mem_univ (0:ℝ))
        hr.1.le (sub_nonneg.mpr hr.2) (by ring)
    rw [mul_zero,add_zero,
      mul_div_cancel₀ _ hr.1.ne',exp_zero,mul_one] at he
    rw [abs_of_nonneg (sub_nonneg.mpr (one_le_exp h)),abs_of_nonneg h]
    linarith only [he,hr.1]
  refine le_trans ?_ (linear_le hr.1 x)
  rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr h)),abs_of_nonpos h]
  linarith only [add_one_le_exp x]

theorem remainder_le (hr : r ∈ Ioc (0:ℝ) 1) (x : ℝ) :
    |exp x - 1 - x| ≤ r^2 * exp (2/r * |x|) := by
  have h : |exp x - 1 - x| ≤ |exp x - 1| * |exp (-x) - 1| := by
    rw [← abs_mul,abs_of_nonneg (show 0 ≤ exp x - 1 - x by linarith only [add_one_le_exp x])]
    refine le_trans ?_ (neg_le_abs _)
    have hh : exp x * exp (-x) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    linarith only [hh,add_one_le_exp (-x)]
  refine h.trans ((mul_le_mul (increment_le hr x) (increment_le hr (-x)) (abs_nonneg _)
    (mul_nonneg hr.1.le (exp_pos _).le)).trans_eq ?_)
  rw [abs_neg,← sq,mul_pow,← exp_natCast_mul]
  push_cast
  congr 2
  ring

theorem Exponential.pays (h : Exponential D a X r C) {u : ℝ}
    (hu : 0 ≤ u) (hy : IsBoundedObservable Y)
    (he : ∀ σ, |Y σ| ≤ u * envelope r X σ) :
    mean D a (fun σ => |Y σ|) ≤ u * C := by
  refine (mean_mono D a hy.abs ((envelope_bounded h.bounded r).smul u) he).trans ?_
  rw [mean_smul]
  exact mul_le_mul_of_nonneg_left h.bound hu

theorem Exponential.first (h : Exponential D a X r C) (hy : IsBoundedObservable Y)
    (he : ∀ σ, |Y σ| ≤ r * exp (|X σ|/r)) :
    mean D a (fun σ => |Y σ|) ≤ r * C := by
  refine h.pays h.range.1.le hy fun σ => (he σ).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr ?_) h.range.1.le)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (abs_nonneg _) one_le_two) h.range.1.le

theorem Exponential.linear (h : Exponential D a X r C) :
    mean D a (fun σ => |X σ|) ≤ r * C :=
  h.first h.bounded fun _ => linear_le h.range.1 _

theorem Exponential.increment (h : Exponential D a X r C) :
    mean D a (fun σ => |exp (X σ) - 1|) ≤ r * C :=
  h.first (Y := fun σ => exp (X σ) - 1)
    ((exp_bounded h.bounded).sub (.of_continuous continuous_const)) fun _ => increment_le h.range _

theorem Exponential.error (h : Exponential D a X r C) :
    mean D a (fun σ => |exp (X σ) - 1 - X σ|) ≤ r^2 * C :=
  h.pays (Y := fun σ => exp (X σ) - 1 - X σ) (sq_nonneg _)
    (((exp_bounded h.bounded).sub (.of_continuous continuous_const)).sub h.bounded)
    fun _ => remainder_le h.range _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price
