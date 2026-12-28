module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Backward
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Interpolate
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact interpolation of a finite transverse interval

The Gregory–Newton coefficients are the actual forward differences at
the first point. On a complex disk about the middle point, the factors
of each falling factorial all have modulus at most the interval length.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide

open Finset Polynomial
open StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram (factorial_cost)

namespace Newton

def series (f : ℕ → ℝ) (R : ℕ) (z : ℂ) : ℂ :=
  ∑ m ∈ range (2*R + 1), (descPochhammer ℂ m).eval (z + R) / m.factorial *
    Complex.ofReal ((fwdDiff 1)^[m] f 0)

theorem differentiable (f : ℕ → ℝ) (R : ℕ) : Differentiable ℂ (series f R) := by
  unfold series
  refine Differentiable.fun_sum fun m _ => ?_
  exact (((descPochhammer ℂ m).differentiable.comp
    (differentiable_id.add_const (R : ℂ))).div_const _).mul_const _

theorem series_node (f : ℕ → ℝ) {R j : ℕ} (hj : j ≤ 2*R) :
    series f R ((j : ℂ) - R) = (f j : ℂ) := by
  have he := shift_eq_sum_fwdDiff_iter 1 f j 0
  simp only [nsmul_eq_mul,Nat.cast_id,mul_one,zero_add] at he
  rw [series,he,Complex.ofReal_sum]
  simp only [sub_add_cancel,← Nat.cast_choose_eq_descPochhammer_div,Complex.ofReal_mul,
    Complex.ofReal_natCast]
  symm
  refine sum_subset (range_mono (Nat.succ_le_succ hj)) fun i _ hi => ?_
  rw [Nat.choose_eq_zero_of_lt (by simpa using hi),Nat.cast_zero,zero_mul]

private theorem factorial_bound {R m : ℕ} (hm : m ≤ 2 * R) {z : ℂ}
    (hz : ‖z‖ ≤ (R : ℝ)) :
    ‖(descPochhammer ℂ m).eval (z + R)‖ ≤ (2 * (R : ℝ))^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : (m : ℝ) ≤ 2 * R := by exact_mod_cast (show m ≤ 2 * R by omega)
    have h₁ : ‖(R : ℂ) - m‖ ≤ (R : ℝ) := by
      rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs,abs_le]
      constructor <;> linarith
    rw [descPochhammer_succ_eval,norm_mul,pow_succ,add_sub_assoc]
    exact mul_le_mul (ih (by omega))
      ((norm_add_le _ _).trans ((add_le_add hz h₁).trans_eq (two_mul _).symm))
      (norm_nonneg _) (by positivity)

private theorem cost {R : ℕ} (hR : 0 < R) (m : ℕ) :
    (2 * (R : ℝ))^m / m.factorial * ((m : ℝ) / (16 * R))^m ≤ (1 / 2 : ℝ)^m := by
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  rw [div_mul_eq_mul_div,← mul_pow,
    show (2 * (R : ℝ)) * (m / (16 * (R : ℝ))) = m * (1 / 8 : ℝ) by field_simp; ring,
    mul_pow,← div_mul_eq_mul_div]
  refine (mul_le_mul_of_nonneg_right (factorial_cost m) (by positivity : 0 ≤ (1 / 8 : ℝ)^m)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.exp_one_lt_three]) _

theorem series_bound {R : ℕ} {C : ℝ} {f : ℕ → ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hf : ∀ m ≤ 2 * R, |(fwdDiff 1)^[m] f 0| ≤ C * ((m : ℝ) / (16 * R))^m)
    {z : ℂ} (hz : ‖z‖ ≤ (R : ℝ)) :
    ‖series f R z‖ ≤ C * 2 := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_geometric_two_le (2*R+1)) hC)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm' := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul (div_le_div_of_nonneg_right (factorial_bound hm' hz) (Nat.cast_nonneg _))
    (hf _ hm') (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (cost hR m) hC

end Newton

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide
end
