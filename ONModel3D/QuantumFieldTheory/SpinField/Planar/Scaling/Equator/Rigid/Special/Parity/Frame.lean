module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Saturation

/-! Finite rotations of a two-index family and the associated
infinitesimal action on a primary multiplet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity

open QFTInfra.CFT Stress Stress.Insertion.Radial
open Stress.Visible.Spin (Family action)
open Matrix Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def rotate (Q : Tensor) (v : Family E) (i j : Fin 3) :=
  ∑ k, Q k i • ∑ l, Q l j • v k l

theorem rotate_neg (v : Family E) (i j : Fin 3) :
    rotate (-1) v i j = v i j := by
  simp [rotate,Matrix.one_apply,ite_smul]

private def rate (a b : Fin 3) : Tensor := single b a 1 - single a b 1

private theorem rate_apply (v : Fin 3 → E) (a b i : Fin 3) :
    (∑ k, rate a b k i • v k) =
      (if i = a then v b else 0) - (if i = b then v a else 0) := by
  simp [rate,Matrix.single_apply,sub_smul,Finset.sum_sub_distrib,and_comm,ite_smul,
    ite_and,Finset.sum_ite_irrel,eq_comm]

private theorem frame_deriv (a b k i : Fin 3) :
    HasDerivAt (fun t => planeFrame a b (-t) k i) (rate a b k i) 0 := by
  have hc := ((Real.hasDerivAt_cos 0).sub_const 1).mul_const
    ((single a a 1 + single b b 1 : Tensor) k i)
  have hs := (Real.hasDerivAt_sin 0).mul_const ((single a b 1 - single b a 1 : Tensor) k i)
  simpa only [planeFrame,rate,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,
    cos_neg,sin_neg,neg_mul,sub_eq_add_neg,sin_zero,cos_zero,neg_zero,zero_mul,add_zero,
    Matrix.neg_apply,zero_add,one_mul,neg_add_rev,neg_neg] using
    ((hc.const_add ((1:Tensor) k i)).fun_sub hs)

private theorem row_deriv (v : Fin 3 → E) (a b i : Fin 3) :
    HasDerivAt (fun t => ∑ k, planeFrame a b (-t) k i • v k)
      ((if i = a then v b else 0) - (if i = b then v a else 0)) 0 := by
  rw [← rate_apply]
  exact HasDerivAt.fun_sum fun k _ => (frame_deriv a b k i).smul_const _

theorem rotate_deriv (v : Family E) (a b i j : Fin 3) :
    HasDerivAt (fun t => rotate (planeFrame a b (-t)) v i j) (action v a b i j) 0 := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (frame_deriv a b k i).smul (row_deriv (v k) a b j)
  have he : planeFrame a b (-0) = 1 := by simp [planeFrame]
  rw [action,add_comm]
  simp only [he,Matrix.one_apply,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_add_distrib,rate_apply] at hd
  exact hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity
end
