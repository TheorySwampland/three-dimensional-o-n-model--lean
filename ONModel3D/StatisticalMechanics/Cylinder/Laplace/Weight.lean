module

public import ONModel3D.StatisticalMechanics.Cylinder.Laplace.Cap
import Mathlib.Tactic

/-! Rationalizing the height defect removes the large angular parameter
from its exponent and gives an integrable Gaussian majorant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Laplace

open Rotor Chart

variable {N : ℕ+} {t : ℝ}

def quadratic (a : Field N) := ∑ i, a i ^ 2

theorem quadratic_nonneg (a : Field N) : 0 ≤ quadratic a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem quadratic_smul (r : ℝ) (a : Field N) : quadratic (r • a) = r^2 * quadratic a := by
  simp only [quadratic,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem height_identity (a : Field N) : height a ^ 2 * (1 + quadratic a) = 1 := by
  rw [quadratic,← norm_pack_sq,height,inv_pow,inv_mul_cancel₀
    (pow_ne_zero _ (norm_pack_pos a).ne')]

theorem height_le (a : Field N) : height a ≤ 1 := by
  apply (sq_le_sq₀ (height_pos a).le zero_le_one).mp
  rw [one_pow]
  exact (le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (quadratic_nonneg a))).trans
    (height_identity a).le

theorem exponent (ht : 0 < t) (a : Field N) :
    let h := height ((Real.sqrt t)⁻¹ • a)
    t * (h - 1) = -(h^2 / (1+h)) * quadratic a := by
  let y := (Real.sqrt t)⁻¹ • a
  have hq : t * quadratic y = quadratic a := by
    unfold y
    rw [quadratic_smul,inv_pow,Real.sq_sqrt ht.le,mul_inv_cancel_left₀ ht.ne']
  change t * (height y - 1) = -(height y^2 / (1+height y)) * quadratic a
  rw [← hq,← neg_div,div_mul_eq_mul_div]
  apply (eq_div_iff (add_pos zero_lt_one (height_pos y)).ne').mpr
  linear_combination t * height_identity y

theorem coefficient_le {a : Field N} (h : a ∈ patch N) :
    1/8 ≤ height a ^ 2 / (1 + height a) := by
  apply (le_div_iff₀ (add_pos zero_lt_one (height_pos a))).mpr
  have h₁ : 1/2 ≤ height a := h
  have h₂ := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1/2) (height_pos a).le).mpr h₁
  linarith only [h₂,height_le a]

theorem scaled_le (ht : 0 < t) (a : Field N) :
    ‖scaled t a‖ ≤ Real.exp (-(1/8) * quadratic a) := by
  rw [scaled,density]
  by_cases h : (Real.sqrt t)⁻¹ • a ∈ patch N
  · rw [Set.indicator_of_mem h,exponent ht,Real.norm_of_nonneg
      (mul_nonneg (pow_nonneg (height_pos _).le _) (Real.exp_pos _).le)]
    refine (mul_le_of_le_one_left (Real.exp_pos _).le
      (pow_le_one₀ (height_pos _).le (height_le _))).trans ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (coefficient_le h)) (quadratic_nonneg a))
  rw [Set.indicator_of_notMem h,norm_zero]
  exact (Real.exp_pos _).le

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Laplace
end
