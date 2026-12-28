module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Rotation
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Second descendant at the spinor endpoint

The square of the Laplacian on a primary is determined by its
energy and rotation Casimir. At energy one and spin one half the
two contributions cancel.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading

namespace Action

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {A : Action W} {B : Form W} {d p : ℝ} {x y : W}

theorem Primary.lower_diagonal (hp : A.Primary d x) (h : A.Law) (i : Fin 3) :
    A.K i (A.P i (A.P i x)) = (4*d+2) • A.P i x := by
  rw [h.kp,hp.lower_raise h,h.dp,hp.eigen,M_diag,LinearMap.zero_apply,map_smul,map_smul,
    ite_eq_left rfl]
  module

theorem Primary.lower_cross (hp : A.Primary d x) (h : A.Law) {i j : Fin 3} (hij : i ≠ j) :
    A.K i (A.P j (A.P j x)) = (-2 : ℝ) • A.P i x - (4 : ℝ) • A.P j (A.M i j x) := by
  simp only [h.kp,hp.kill,h.mp,ite_eq_right hij,ite_true,map_zero,map_sub,map_smul,
    add_zero,sub_zero]
  module

theorem Radial.second_pair (hb : A.Radial B) (h : A.Law) (hp : A.Primary d x)
    (i j : Fin 3) :
    B (A.P i (A.P i x)) (A.P j (A.P j x)) =
      (if i = j then (8*d^2+8*d) * B x x else 0) -
        4*d*B x x - 8*B (A.M i j x) (A.M i j x) := by
  rw [hb.adj]
  by_cases hij : i = j
  · subst j
    rw [hp.lower_diagonal h,map_smul,smul_eq_mul,hb.raised_square h hp,ite_eq_left rfl,
      M_diag,LinearMap.zero_apply,map_zero]
    ring
  rw [hp.lower_cross h hij,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    hb.raised_square h hp,← hb.reverse,h.kp,hp.kill,map_zero,ite_eq_right (Ne.symm hij),
    ite_eq_right hij,A.M_swap j i,LinearMap.neg_apply]
  simp only [zero_add,zero_sub,smul_neg,neg_neg,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem Radial.rotation_sum (hb : A.Radial B) (h : A.Law) (x : W) :
    ∑ i, ∑ j, B (A.M i j x) (A.M i j x) = 2 * B x (A.casimir x) := by
  rw [hb.casimir_square h]
  simp [Fin.sum_univ_three,M]
  ring

theorem Radial.second_square (hb : A.Radial B) (h : A.Law) (hp : A.Primary d x) :
    B (A.laplace x) (A.laplace x) =
      (24*d^2-12*d) * B x x - 16 * B x (A.casimir x) := by
  simp only [laplace,map_sum,LinearMap.sum_apply,hb.second_pair h hp,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum]
  rw [Finset.sum_comm,hb.rotation_sum h]
  ring

theorem Radial.spinor_laplace (hb : A.Radial B) (h : A.Law)
    (hp : A.Primary 1 x) (hs : A.Spin 1 x) : A.laplace x = 0 := by
  apply hb.toPositive.zero
  unfold Spin at hs
  rw [hb.second_square h hp,hs,map_smul,smul_eq_mul,Nat.cast_one]
  ring


end Action

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading
end
