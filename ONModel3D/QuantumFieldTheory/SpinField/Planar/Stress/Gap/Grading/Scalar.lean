module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Adjoint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# First and second descendants of a scalar primary
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading

namespace Action

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {A : Action W} {B : Form W} {d p : ℝ} {x y : W}

theorem Scalar.rotation (hs : A.Scalar x) (i j : Fin 3) : A.M i j x = 0 := by
  unfold Scalar at hs
  fin_cases i <;> fin_cases j <;> simp [M,hs]

theorem Primary.lower_raise (hp : A.Primary d x) (h : A.Law) (i : Fin 3) :
    A.K i (A.P i x) = (2*d) • x := by
  rw [h.kp,hp.kill,map_zero,zero_add,ite_eq_left rfl,hp.eigen,M_diag,LinearMap.zero_apply,smul_zero,
    sub_zero,smul_smul]

theorem Radial.raised_square (hb : A.Radial B) (h : A.Law) (hp : A.Primary d x)
    (i : Fin 3) : B (A.P i x) (A.P i x) = 2*d * B x x := by
  rw [hb.adj,hp.lower_raise h,map_smul,smul_eq_mul]

theorem Radial.nonneg (hb : A.Radial B) (h : A.Law) (hp : A.Primary d x) (hx : x ≠ 0) :
    0 ≤ d := by
  have hs := hb.toPositive.nonneg (A.P 0 x)
  rw [hb.raised_square h hp] at hs
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hs (hb.pos x hx)) two_pos

theorem Radial.zero_translation (hb : A.Radial B) (h : A.Law) (hp : A.Primary 0 x)
    (i : Fin 3) : A.P i x = 0 := by
  apply hb.toPositive.zero
  rw [hb.raised_square h hp,mul_zero,zero_mul]

theorem Radial.zero_rotation (hb : A.Radial B) (h : A.Law) (hp : A.Primary 0 x)
    (i j : Fin 3) : A.M i j x = 0 := by
  have he := h.kp i j x
  simp only [hb.zero_translation h hp,hp.kill,map_zero,hp.eigen,zero_smul,
    smul_zero,ite_self,zero_add,zero_sub,eq_neg_iff_add_eq_zero] at he
  exact (smul_eq_zero.mp (by simpa using he : (2 : ℝ) • A.M i j x = 0)).resolve_left two_ne_zero

theorem Scalar.lower_square (hs : A.Scalar x) (h : A.Law) (hp : A.Primary d x)
    (i j : Fin 3) :
    A.K i (A.P j (A.P j x)) =
      (if i = j then (4*d+4) • A.P i x else 0) - (2 : ℝ) • A.P i x := by
  by_cases hij : i = j
  · subst j
    rw [h.kp,hp.lower_raise h,h.dp,hp.eigen,M_diag,LinearMap.zero_apply,map_smul,map_smul,
      ite_eq_left rfl,ite_eq_left rfl]
    module
  rw [h.kp,h.kp,hp.kill,h.mp,hs.rotation]
  simp [hij]

theorem Scalar.lower_laplace (hs : A.Scalar x) (h : A.Law) (hp : A.Primary d x)
    (i : Fin 3) :
    A.K i (A.laplace x) = (4*(d-1/2)) • A.P i x := by
  simp only [laplace,map_sum,hs.lower_square h hp,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin]
  module

theorem Radial.laplace_square (hb : A.Radial B) (h : A.Law)
    (hp : A.Primary d x) (hs : A.Scalar x) :
    B (A.laplace x) (A.laplace x) = 24*d*(d-1/2) * B x x := by
  conv_lhs => lhs; arg 2; unfold laplace
  simp only [map_sum,LinearMap.sum_apply,hb.adj,hs.lower_laplace h hp,map_smul,smul_eq_mul,
    hp.lower_raise h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat]
  ring

theorem Radial.scalar_bound (hb : A.Radial B) (h : A.Law)
    (hp : A.Primary d x) (hx : x ≠ 0) (hs : A.Scalar x) (hd : d ≠ 0) :
    1/2 ≤ d := by
  have hd' := (hb.nonneg h hp hx).lt_of_ne hd.symm
  have hu := hb.toPositive.nonneg (A.laplace x)
  rw [hb.laplace_square h hp hs] at hu
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hu (hb.pos x hx))
    (mul_pos (by norm_num) hd'))

theorem Radial.laplace_zero (hb : A.Radial B) (h : A.Law)
    (hp : A.Primary (1/2) x) (hs : A.Scalar x) : A.laplace x = 0 := by
  apply hb.toPositive.zero
  rw [hb.laplace_square h hp hs,sub_self,mul_zero,zero_mul]


end Action

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading
end
