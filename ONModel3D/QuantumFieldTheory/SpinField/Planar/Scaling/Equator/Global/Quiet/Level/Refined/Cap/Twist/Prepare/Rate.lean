module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Prepare.Both
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Interior.Barrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single linear choice of the two logarithmic accuracies gives an exponential operator budget independent of the modular time horizon. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Prepare

open Real (exp)
variable {C d k : ℝ} {n : ℕ}

theorem absorb (hC : 0 ≤ C) (hk : 1 ≤ k) (s : ℝ) :
    C * (exp ((C+2)*k)) ^ s ≤ exp (C*k+(C+2)*k*s) := by
  rw [Real.exp_add,Real.exp_mul ((C+2)*k)]
  have h : C ≤ exp (C*k) :=
    (le_mul_of_one_le_right hC hk).trans (by linarith only [Real.add_one_le_exp (C*k)])
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem weight (hC : 0 ≤ C) (hd : 0 < d) (hn : d+1 ≤ (n:ℝ)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ k : ℝ, 1 ≤ k → ∃ T : ℝ, 2 ≤ T ∧ ∃ r : ℝ, 1 ≤ r ∧
      exp (Interior.rate*r) * (C*T^d) ≤ exp (A*k) ∧
      C*T^(d-(n:ℝ)) + C*T^d*exp (-r) ≤ exp (-k) := by
  let b := C+(C+2)*d
  have hb : 0 ≤ b := by unfold b; positivity
  have hg : 1 ≤ b+2 := by linarith
  refine ⟨Interior.rate*(b+2)+b,le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le Interior.rate_ge hg) hb,
    fun k hk => ?_⟩
  have ht : 2 ≤ exp ((C+2)*k) := by
    have h := le_mul_of_one_le_right (show 0 ≤ C+2 by positivity) hk
    linarith only [h,hC,Real.add_one_le_exp ((C+2)*k)]
  refine ⟨_,ht,_,one_le_mul_of_one_le_of_one_le hg hk,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left (absorb hC hk d) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    unfold b
    ring
  apply le_trans _ (double_error hk)
  apply add_le_add
  · refine (absorb hC hk _).trans (Real.exp_le_exp.mpr ?_)
    have h := mul_le_mul_of_nonneg_left hn
      (mul_nonneg (show 0 ≤ C+2 by positivity) (zero_le_one.trans hk))
    linarith only [h]
  refine (mul_le_mul_of_nonneg_right (absorb hC hk d) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  unfold b
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Prepare
end
