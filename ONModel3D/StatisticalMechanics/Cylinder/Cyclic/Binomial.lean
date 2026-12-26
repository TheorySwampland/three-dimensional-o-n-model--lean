module

public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Definition
import Mathlib.Tactic

/-! The left minus right action and its finite differences on real matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic

open PhaseDiagram.Decay.Deficit Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {I : Type} [Fintype I] [DecidableEq I] {D Q U : Matrix I I ℝ} {P k m : ℕ}

def ad (D : Matrix I I ℝ) : Module.End ℝ (Matrix I I ℝ) :=
  LinearMap.mulLeft ℝ D - LinearMap.mulRight ℝ D

theorem mulLeft_pow (D X : Matrix I I ℝ) (k : ℕ) :
    ((LinearMap.mulLeft ℝ D : Module.End ℝ (Matrix I I ℝ)) ^ k) X = D ^ k * X := by
  induction k with
  | zero => rw [pow_zero, pow_zero, one_apply_eq_self, one_mul]
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, ih, LinearMap.mulLeft_apply, mul_assoc]

theorem mulRight_pow (D X : Matrix I I ℝ) (k : ℕ) :
    ((LinearMap.mulRight ℝ D : Module.End ℝ (Matrix I I ℝ)) ^ k) X = X * D ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, one_apply_eq_self, mul_one]
  | succ k ih =>
    rw [pow_succ', pow_succ, mul_apply_eq_comp, ih, LinearMap.mulRight_apply, mul_assoc]

theorem ad_pow (D X : Matrix I I ℝ) (k : ℕ) :
    (ad D ^ k) X = ∑ j : Fin (k+1), coeff k j • (D ^ j.val * X * D ^ (k-j.val)) := by
  have hc : Commute (LinearMap.mulLeft ℝ D : Module.End ℝ (Matrix I I ℝ))
      (LinearMap.mulRight ℝ D) := by
    apply LinearMap.ext
    intro Y
    rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, LinearMap.mulLeft_apply, mul_assoc]
  rw [ad, sub_eq_add_neg, hc.neg_right.add_pow, Finset.sum_range, LinearMap.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ, LinearMap.smul_apply, mul_apply_eq_comp,
    ← neg_one_smul ℝ, smul_pow, LinearMap.smul_apply, mulRight_pow, map_smul, mulLeft_pow,
    smul_smul, coeff, mul_comm (↑(k.choose j.val) : ℝ), mul_assoc]

theorem ad_sub (D : Matrix I I ℝ) : ad D = (-1 : ℝ) • ad (1-D) := by
  apply LinearMap.ext
  intro X
  simp only [ad, LinearMap.smul_apply, neg_one_smul, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, sub_mul, one_mul, mul_sub, mul_one]
  abel

theorem difference_eq (D X : Matrix I I ℝ) (P k : ℕ) :
    difference D P k X = D ^ P * (ad D ^ k) X * D ^ P := by
  rw [difference, ad_pow, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, pow_add, add_comm P (k-j.val), pow_add]
  simp only [mul_assoc]

theorem difference_sub (D X : Matrix I I ℝ) (P k : ℕ) :
    difference D P k X = (-1 : ℝ) ^ k • ∑ j : Fin (k+1), coeff k j •
      ((D ^ P * (1-D) ^ j.val) * X * ((1-D) ^ (k-j.val) * D ^ P)) := by
  rw [difference_eq, ad_sub D, smul_pow, LinearMap.smul_apply, ad_pow, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  exact congrArg ((_ : ℝ) • ·) (sum_congr rfl fun j _ => by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    simp only [mul_assoc])

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic
end
