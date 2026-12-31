module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Activity

/-! Pass a signed letter array through the actual finite law. This
preserves its full sum and contracts its absolute cost. A change
of law cancels in the sum without any positivity of the array. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift

open Finset Activity
open UniqueCFT.Report (Law)

variable {X Y A : Type*} [Fintype X] [Fintype Y] [AddCommGroup A] [Module ℝ A]

def push (K : X → Law Y) (f : X → A) (y : Y) :=
  ∑ x, (K x).mass y • f x

theorem sum_push (K : X → Law Y) (f : X → A) :
    ∑ y, push K f y = ∑ x, f x := by
  unfold push
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_smul,Law.total,one_smul]

theorem change_sum (K J : X → Law Y) (f : X → A) :
    ∑ y, (push K f y - push J f y) = 0 := by
  rw [sum_sub_distrib,sum_push,sum_push,sub_self]

theorem push_sub (K : X → Law Y) (f g : X → A) :
    push K (f-g) = push K f - push K g := by
  funext y
  simp only [push,Pi.sub_apply,smul_sub,sum_sub_distrib]

theorem push_smul (K : X → Law Y) (f : X → A) (c : ℝ) :
    push K (c • f) = c • push K f := by
  funext y
  simp only [push,Pi.smul_apply,smul_sum]
  exact sum_congr rfl fun x _ => smul_comm _ _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem push_cost (K : X → Law Y) (f : X → E) : size (push K f) ≤ size f := by
  unfold size push
  refine (sum_le_sum fun y _ => norm_sum_le _ _).trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [norm_smul,Real.norm_of_nonneg ((K x).positive _).le]
  rw [← sum_mul,Law.total,one_mul]

theorem change_cost (K J : X → Law Y) {r : ℝ} (f : X → E)
    (h : ∀ x, ∑ y, |(K x).mass y - (J x).mass y| ≤ r) :
    size (push K f - push J f) ≤ r * size f := by
  simp only [size,push,Pi.sub_apply,← sum_sub_distrib,← sub_smul]
  refine (sum_le_sum fun y _ => norm_sum_le _ _).trans ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun x _ => ?_
  simp only [norm_smul,Real.norm_eq_abs]
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift
end
