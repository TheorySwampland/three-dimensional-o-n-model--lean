module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Special.Transport
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module

/-! At first order a special conformal motion rotates the frame
by a skew matrix and a tensor polarization by its commutator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Stress.Geometry Matrix Insertion
open scoped Topology ContDiff

namespace WardFlux
namespace Chart

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {u : Point 2} {j : Fin 3}
    {n : ℕ} {x : Config 2 n}

theorem move_deriv (j : Fin 3) (v : Point 2) :
    HasDerivAt (fun t => move j t v) (specialField v j) 0 := by
  have hd := (den_deriv j v).inv (by simp [den_zero])
  have hn := (((hasDerivAt_id' (0 : ℝ)).mul_const (radius v ^ 2)).smul_const
    (axis (d := 2) j)).const_sub v
  refine (hd.smul hn).congr_deriv ?_
  simp only [Pi.inv_apply, den_zero, inv_one, one_pow, div_one, one_mul, zero_mul, zero_smul, one_smul,
    sub_zero, specialField]
  module

private theorem normal_reflected (j : Fin 3) (t : ℝ) (u : Point 2) :
    normal j t u ᵥ* reflection (axis j) = -(axis j) + t • u := by
  rw [← mulVec_transpose, reflection_symm, normal, ← axis_reflection,
    mulVec_add, mulVec_smul, mulVec_mulVec]
  have hr := reflection_orthogonal (axis_ne j)
  rw [reflection_symm] at hr
  rw [hr, one_mulVec, axis_reflection]
  have he : axis (d := 2) j j = 1 := by simp [axis]
  rw [he]
  module

private theorem rotor_entry (j a b : Fin 3) (t : ℝ) (u : Point 2) :
    rotor j t u a b = reflection (axis (d := 2) j) a b -
      (2 * (den j t u)⁻¹) * (normal j t u a * (-(axis j b) + t * u b)) := by
  rw [rotor, reflection, interaction_radius, normal_sq, sub_mul, one_mul,
    Matrix.smul_mul, vecMulVec_mul, normal_reflected, Matrix.sub_apply, Matrix.smul_apply,
    vecMulVec_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    div_eq_mul_inv]

theorem rotor_deriv (j : Fin 3) (u : Point 2) (a b : Fin 3) :
    HasDerivAt (fun t => rotor j t u a b) (specialFrame u j a b) 0 := by
  let p : Point 2 := axis j
  have hh := ((den_deriv j u).inv (by simp [den_zero])).const_mul 2
  have ha : HasDerivAt (fun t => normal j t u a) (u a - (2 * u j) * p a) 0 := by
    exact (((hasDerivAt_id' (0 : ℝ)).mul_const (u a - (2 * u j) * p a)).const_add (p a)).congr_deriv
      (one_mul _)
  have hb := ((hasDerivAt_id' (0 : ℝ)).mul_const (u b)).const_add (-(p b))
  have hd := (hh.mul (ha.mul hb)).const_sub (reflection p a b)
  rw [funext (fun t => rotor_entry j a b t u)]
  refine hd.congr_deriv ?_
  simp only [specialFrame, den_zero, normal, zero_mul, zero_smul, add_zero, p, Pi.mul_apply, Pi.inv_apply, inv_one,
    Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul]
  ring

private theorem product_deriv {F H : ℝ → Tensor} {A B : Tensor}
    (hf : ∀ a b, HasDerivAt (fun t => F t a b) (A a b) 0)
    (hh : ∀ a b, HasDerivAt (fun t => H t a b) (B a b) 0) (a b : Fin 3) :
    HasDerivAt (fun t => (F t * H t) a b) ((A * H 0 + F 0 * B) a b) 0 := by
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hf a k).mul (hh k b)

theorem specialFrame_skew (j : Fin 3) (v : Point 2) :
    (specialFrame v j).transpose = -specialFrame v j := by
  ext a b
  simp only [specialFrame, Matrix.transpose_apply, Matrix.smul_apply, Matrix.neg_apply,
    Matrix.sub_apply, vecMulVec_apply, smul_eq_mul]
  ring

theorem rotated_zero (j : Fin 3) (v : Point 2) (A : Tensor) : rotated j 0 v A = A := by
  simp [rotated, rotor_zero]

theorem rotated_deriv (j : Fin 3) (v : Point 2) (A : Tensor) (a b : Fin 3) :
    HasDerivAt (fun t => rotated j t v A a b)
      ((specialFrame v j * A - A * specialFrame v j) a b) 0 := by
  let Q := fun t => rotor j t v
  have h₁ := product_deriv (F := Q) (H := fun _ => A) (B := 0) (rotor_deriv j v)
    (fun i k => hasDerivAt_const _ _)
  have h₂ := product_deriv (F := fun t => Q t * A) (H := fun t => (Q t).transpose)
    (B := (specialFrame v j).transpose) h₁ (fun i k => rotor_deriv j v k i) a b
  simp only [Q, rotor_zero, mul_zero, add_zero, one_mul, transpose_one, mul_one,
    specialFrame_skew, mul_neg, ← sub_eq_add_neg] at h₂
  exact h₂

end Chart
end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
