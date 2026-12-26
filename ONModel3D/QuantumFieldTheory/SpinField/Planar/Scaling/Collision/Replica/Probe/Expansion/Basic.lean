module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Definition

/-! Linearity in the additional real probe, with the external word
and the signed vertical field held fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe

open NonGaussian.Bridge

variable {I E : Type}

theorem continuous_single (i : I) : Continuous (single i) :=
  (continuous_overlap i).div_const 2

variable [Fintype I] [Fintype E] (g : Graph I E)
    (v : I → ℝ) (P N : List (Bool × I))

theorem insert_one : insert g v P N 1 = physical g v P N := by
  simp only [insert, Pi.one_apply, mul_one, physical]

private theorem continuous_integrand {F : Sample I → ℝ} (hF : Continuous F) :
    Continuous fun s => word (spin s) P N * tilt v s * F s :=
  ((continuous_word continuous_spin P N).mul (continuous_tilt v)).mul hF

theorem insert_add {F G : Sample I → ℝ} (hF : Continuous F) (hG : Continuous G) :
    insert g v P N (fun s => F s + G s) = insert g v P N F + insert g v P N G := by
  simp only [insert, mul_add]
  exact mean_add g (continuous_integrand v P N hF) (continuous_integrand v P N hG)

theorem insert_sub {F G : Sample I → ℝ} (hF : Continuous F) (hG : Continuous G) :
    insert g v P N (fun s => F s - G s) = insert g v P N F - insert g v P N G := by
  simp only [insert, mul_sub]
  exact mean_sub g (continuous_integrand v P N hF) (continuous_integrand v P N hG)

theorem insert_const_mul (c : ℝ) (F : Sample I → ℝ) :
    insert g v P N (fun s => c * F s) = c * insert g v P N F := by
  simp only [insert, mul_left_comm _ c, mean_const_mul]

theorem insert_mul_const (F : Sample I → ℝ) (c : ℝ) :
    insert g v P N (fun s => F s * c) = insert g v P N F * c := by
  simp only [mul_comm _ c, insert_const_mul]

theorem insert_div (F : Sample I → ℝ) (c : ℝ) :
    insert g v P N (fun s => F s / c) = insert g v P N F / c := by
  simp only [div_eq_mul_inv, insert_mul_const]

theorem insert_const (c : ℝ) :
    insert g v P N (fun _ => c) = c * insert g v P N 1 := by
  simpa only [Pi.one_apply, mul_one] using insert_const_mul g v P N c 1

theorem insert_sum {J : Type} (t : Finset J) (F : J → Sample I → ℝ)
    (h : ∀ j ∈ t, Continuous (F j)) :
    insert g v P N (fun s => ∑ j ∈ t, F j s) = ∑ j ∈ t, insert g v P N (F j) := by
  simp only [insert, Finset.mul_sum]
  exact mean_finsetSum g t _ fun j hj => continuous_integrand v P N (h j hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe
