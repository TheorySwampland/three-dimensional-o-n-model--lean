module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Success.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Changing the law of the classical outcomes after a successful
remote operation. The comparison uses a free level and is still
valid when the entire success probability is zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success

open Real
open Equator.Prior.Amplitude.Schmidt (tangent)

variable {H : Type*} [NormedAddCommGroup H]
    {ι κ : Type*} [Fintype ι] [Fintype κ] {x y : H}

private theorem lower (h : ‖x‖^2 ≤ ‖y‖^2) :
    -(‖x‖^2 * log (‖y‖^2)) ≤ Event.label x := by
  rw [Event.label,negMulLog,neg_mul]
  by_cases hx : x = 0
  · simp [hx]
  exact neg_le_neg (mul_le_mul_of_nonneg_left
    (log_le_log (sq_pos_of_pos (norm_pos_iff.mpr hx)) h) (sq_nonneg _))

private theorem upper (h : ‖x‖^2 ≤ ‖y‖^2) (V : ℝ) :
    Event.label x ≤ exp (-V) * ‖y‖^2 + ‖x‖^2 * V - ‖x‖^2 * log (‖y‖^2) := by
  rcases (sq_nonneg ‖y‖).eq_or_lt with hy|hy
  · have hx := le_antisymm (h.trans_eq hy.symm) (sq_nonneg _)
    simp [Event.label,hx,← hy]
  have ht := tangent (sq_nonneg ‖x‖) (mul_pos (exp_pos (-V)) hy)
  rw [log_mul (exp_pos _).ne' hy.ne',log_exp] at ht
  rw [Event.label]
  linarith only [ht,sq_nonneg ‖x‖]

structure Rows (H : Type*) [NormedAddCommGroup H] (ι κ : Type*) [Fintype ι] [Fintype κ] where
  base : H
  left : ι → H
  right : κ → H
  both : ι → κ → H
  first : ∑ i, ‖left i‖^2 = ‖base‖^2
  second : ∑ j, ‖right j‖^2 = ‖base‖^2
  row : ∀ i, ∑ j, ‖both i j‖^2 = ‖left i‖^2
  col : ∀ j, ∑ i, ‖both i j‖^2 = ‖right j‖^2

namespace Rows

variable {a b : Rows H ι κ}

def Under (a b : Rows H ι κ) : Prop :=
  ∀ i j, ‖a.both i j‖^2 ≤ ‖b.both i j‖^2

theorem Under.left_le (h : Under a b) (i : ι) : ‖a.left i‖^2 ≤ ‖b.left i‖^2 := by
  rw [← a.row,← b.row]
  exact Finset.sum_le_sum fun j _ => h i j

theorem Under.right_le (h : Under a b) (j : κ) : ‖a.right j‖^2 ≤ ‖b.right j‖^2 := by
  rw [← a.col,← b.col]
  exact Finset.sum_le_sum fun i _ => h i j

theorem Under.base_le (h : Under a b) : ‖a.base‖^2 ≤ ‖b.base‖^2 := by
  rw [← a.first,← b.first]
  exact Finset.sum_le_sum fun i _ => h.left_le i

def point (b : Rows H ι κ) (i : ι) (j : κ) : ℝ :=
  log (‖b.both i j‖^2) + log (‖b.base‖^2) - log (‖b.left i‖^2) - log (‖b.right j‖^2)

theorem compare (h : Under a b) (V : ℝ) :
    Event.classicalInfo a.base a.left a.right a.both ≤
      2 * (exp (-V) * ‖b.base‖^2 + ‖a.base‖^2 * V) +
        ∑ i, ∑ j, ‖a.both i j‖^2 * b.point i j := by
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun i _ => upper (h.left_le i) V
  have h₂ := Finset.sum_le_sum (s := Finset.univ) fun j _ => upper (h.right_le j) V
  have h₃ := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => lower (h i j)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
    a.first,a.second,b.first,b.second] at h₁ h₂
  simp only [Finset.sum_neg_distrib] at h₃
  simp only [Event.classicalInfo,point,mul_sub,mul_add,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.sum_mul,a.row,a.first]
  rw [Finset.sum_comm (f := fun i j => ‖a.both i j‖^2 * log (‖b.right j‖^2))]
  simp only [← Finset.sum_mul,a.col]
  linarith only [h₁,h₂,h₃,lower h.base_le]

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success
end
