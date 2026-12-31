module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Push

/-! In an isolated component the scalar replacement acts only after
the entire child law has been applied. Every exterior linear test
that identifies the old and new scalar gets exactly the same value
on each prescribed parent letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift

open Finset Activity
open UniqueCFT.Report (Law)

variable {X Y E : Type*} [Fintype X] [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : X → Law Y) (p : Law Y) (f : X → E) (R : E)

def replace (K : X → Law Y) (p : Law Y) (f : X → E) (R : E) (y : Y) :=
  residue p (push K f) y + p.mass y • R

theorem replace_sum : ∑ y, replace K p f R y = R := by
  unfold replace
  rw [sum_add_distrib,sum_residue,zero_add,← sum_smul,p.total,one_smul]

theorem replace_same : replace K p f (∑ x, f x) = push K f := by
  funext y
  rw [replace,residue,sum_push,sub_add_cancel]

theorem replace_test {A : Type*} [AddCommGroup A] [Module ℝ A]
    (φ : E →ₗ[ℝ] A) (h : φ R = φ (∑ x, f x)) (y : Y) :
    φ (replace K p f R y) = φ (push K f y) := by
  rw [replace,residue,sum_push,map_add,map_sub,map_smul,map_smul,h,sub_add_cancel]

theorem replace_cost : size (replace K p f R) ≤ 2*size f + ‖R‖ := by
  have he : (∑ y, ‖p.mass y • R‖) = ‖R‖ := by
    simp only [norm_smul,Real.norm_of_nonneg (p.positive _).le]
    rw [← sum_mul,p.total,one_mul]
  have ht := sum_le_sum (s := univ) fun y _ =>
    norm_add_le (residue p (push K f) y) (p.mass y • R)
  rw [sum_add_distrib,he] at ht
  exact ht.trans (add_le_add ((size_residue p _).trans
    (mul_le_mul_of_nonneg_left (push_cost K f) zero_le_two)) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift
end
