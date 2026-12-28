module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Form
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Dilation and rotation adjoints from the translation adjoint
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading

namespace Action

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {A : Action W} {B : Form W} {d p : ℝ} {x y : W}

@[simp] theorem M_diag (A : Action W) (i : Fin 3) : A.M i i = 0 := by
  fin_cases i <;> rfl

theorem M_swap (A : Action W) (i j : Fin 3) : A.M i j = -A.M j i := by
  fin_cases i <;> fin_cases j <;> simp [M]

theorem Radial.symmetric (hb : A.Radial B) (h : A.Law) (x y : W) :
    B (A.D x) y = B x (A.D y) := by
  have hu := hb.commutator 0 0 x y
  simp only [h.kp,ite_true,M_diag,LinearMap.zero_apply,smul_zero,sub_zero,
    add_sub_cancel_left,map_smul,LinearMap.smul_apply,smul_eq_mul] at hu
  linarith only [hu]

theorem Radial.skew_M (hb : A.Radial B) (h : A.Law) (i j : Fin 3) (x y : W) :
    B (A.M i j x) y = -B x (A.M i j y) := by
  by_cases hij : i = j
  · simp [hij]
  have hu := hb.commutator i j x y
  rw [h.kp,h.kp,A.M_swap j i,ite_eq_right hij,ite_eq_right (Ne.symm hij)] at hu
  simp only [map_sub,map_neg,map_smul,LinearMap.neg_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,add_zero] at hu
  linarith only [hu]

theorem Radial.skew (hb : A.Radial B) (h : A.Law) (i : Fin 3) (x y : W) :
    B (A.T i x) y = -B x (A.T i y) := by
  fin_cases i
  · exact hb.skew_M h 1 2 x y
  · exact hb.skew_M h 2 0 x y
  · exact hb.skew_M h 0 1 x y

def casimirMap (A : Action W) : Module.End ℝ W where
  toFun := A.casimir
  map_add' x y := by simp only [casimir,map_add,Finset.sum_add_distrib,neg_add]
  map_smul' a x := by simp only [casimir,map_smul,RingHom.id_apply,Finset.smul_sum,smul_neg]

@[simp] theorem casimirMap_apply (A : Action W) (x : W) :
    A.casimirMap x = A.casimir x := rfl

theorem Law.casimir_D (h : A.Law) (x : W) :
    A.casimir (A.D x) = A.D (A.casimir x) := by
  simp only [casimir,map_sum,map_neg,h.dt]

theorem Radial.casimir_symm (hb : A.Radial B) (h : A.Law) (x y : W) :
    B (A.casimir x) y = B x (A.casimir y) := by
  simp only [casimir,map_sum,map_neg,LinearMap.neg_apply,LinearMap.sum_apply,hb.skew h,neg_neg]

theorem Radial.casimir_square (hb : A.Radial B) (h : A.Law) (x : W) :
    B x (A.casimir x) = ∑ i, B (A.T i x) (A.T i x) := by
  simp only [casimir,map_neg,map_sum,hb.skew h,Finset.sum_neg_distrib]

theorem Radial.scalar_of_spin_zero (hb : A.Radial B) (h : A.Law)
    (hs : A.Spin 0 x) : A.Scalar x := by
  have he := hb.casimir_square h x
  unfold Spin at hs
  simp only [hs,Nat.cast_zero,zero_div,zero_mul,zero_smul,map_zero] at he
  exact fun i => hb.toPositive.zero
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hb.toPositive.nonneg (A.T j x))).mp
      he.symm i (Finset.mem_univ i))


end Action

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading
end
