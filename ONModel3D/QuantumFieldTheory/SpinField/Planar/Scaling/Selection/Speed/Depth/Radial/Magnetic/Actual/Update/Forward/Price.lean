module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Forward.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Absorb the exponential truncation error and the cost of the second change of representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Forward

open Real (exp log)

variable {c C T y : ℝ} {j N : ℕ}

theorem exponential (hc : 0 < c) (hy : 0 < y) (hy' : y ≤ 1)
    (ht : (j:ℝ)/c ≤ T) (hN : T*(1-log y) ≤ N) :
    exp (-(c*N)) ≤ y^j := by
  have hh := (mul_le_mul_of_nonneg_right ht
    (sub_nonneg.mpr ((Real.log_nonpos hy.le hy').trans zero_le_one))).trans hN
  rw [div_mul_eq_mul_div,div_le_iff₀ hc] at hh
  rw [← Real.exp_log hy,← Real.exp_natCast_mul]
  exact Real.exp_le_exp.mpr (by linarith only [hh,Nat.cast_nonneg (α := ℝ) j])

theorem price (hc : 0 < c) (hC : 0 ≤ C) (hy : 0 < y) (hy' : y ≤ 1)
    (h : y ≤ 1/(1+C)) (ht : ((j+1:ℕ):ℝ)/c ≤ T)
    (hN : T*(1-log y) ≤ N) :
    y^((Clip.length j:ℝ)/2)+C*exp (-(c*N)) ≤ y^j := by
  have hu : y^((Clip.length j:ℝ)/2) ≤ y^(j+1) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge hy hy'
    unfold Clip.length
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) j]
  refine (add_le_add hu (mul_le_mul_of_nonneg_left (exponential hc hy hy' ht hN) hC)).trans ?_
  have hv := (le_div_iff₀ (by positivity : 0 < 1+C)).mp h
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left hv (pow_nonneg hy.le j)]

theorem shift_price (hy : 0 < y) (h : y ≤ 1/3) (v u : ℕ) :
    y^(-(v:ℝ)) + 2*y^(-(u:ℝ)) ≤ y^(-((v+u+1:ℕ):ℝ)) := by
  have hy' : y ≤ 1 := by linarith only [h]
  have h₁ : y^(-(v:ℝ)) ≤ y^(-((v+u:ℕ):ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hy hy' (neg_le_neg (Nat.cast_le.mpr (Nat.le_add_right _ _)))
  have h₂ : y^(-(u:ℝ)) ≤ y^(-((v+u:ℕ):ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hy hy' (neg_le_neg (Nat.cast_le.mpr (Nat.le_add_left _ _)))
  have h₃ : 3 ≤ y⁻¹ := by
    rw [← one_div,le_div_iff₀ hy]
    linarith only [h]
  rw [Nat.cast_add (v+u) 1,Nat.cast_one,neg_add,Real.rpow_add hy,Real.rpow_neg_one]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (Real.rpow_pos_of_pos hy (-((v+u:ℕ):ℝ))).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Forward
end
