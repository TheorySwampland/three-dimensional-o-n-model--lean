module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi

/-! Gaussian weights in finitely many real variables. The mass decreases
at most polynomially in the inverse variance, and the weight absorbs an
exponential of the absolute values of the variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open MeasureTheory

namespace Separation

variable {I : Type*} [Fintype I] {s : ℝ}

/-- The unnormalized Gaussian weight of variance `1 / s` in each variable. -/
def bell (s : ℝ) (x : I → ℝ) : ℝ := Real.exp (-(s/2) * ∑ i, (x i)^2)

theorem bell_pos (s : ℝ) (x : I → ℝ) : 0 < bell s x := Real.exp_pos _

theorem continuous_bell (s : ℝ) : Continuous (bell (I := I) s) := by
  unfold bell
  fun_prop

theorem bell_eq_prod (s : ℝ) (x : I → ℝ) :
    bell s x = ∏ i, Real.exp (-(s/2) * (x i)^2) := by
  rw [bell,Finset.mul_sum,Real.exp_sum]

variable (I) in
/-- Total mass of the weight. -/
def mass (s : ℝ) : ℝ := ∫ x : I → ℝ, bell s x

theorem mass_eq (s : ℝ) : mass I s = Real.sqrt (Real.pi / (s/2)) ^ Fintype.card I := by
  simp only [mass,bell_eq_prod]
  rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ => Real.exp (-(s/2) * t^2)),
    integral_gaussian]

theorem mass_shift (s : ℝ) (y : I → ℝ) : (∫ x : I → ℝ, bell s (x-y)) = mass I s :=
  integral_sub_right_eq_self (bell s) y

theorem one_le_mass (hs : 1 ≤ s) : 1 ≤ s ^ Fintype.card I * mass I s := by
  have hp : 0 < s := zero_lt_one.trans_le hs
  rw [mass_eq,← mul_pow]
  apply one_le_pow₀
  rw [← Real.sqrt_sq hp.le,← Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le]
  apply Real.one_le_sqrt.mpr
  have he : s^2 * (Real.pi / (s/2)) = s * (2 * Real.pi) := by
    field_simp
  rw [he]
  nlinarith [Real.two_le_pi]

/-- An integrable bound for all products of a weight and an exponential. -/
def majorant (x : I → ℝ) : ℝ := ∏ i, Real.exp (|x i| - (x i)^2/8)

theorem majorant_nonneg (x : I → ℝ) : 0 ≤ majorant x :=
  Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le

theorem majorant_eq (x : I → ℝ) :
    majorant x = Real.exp (∑ i, |x i|) * Real.exp (-(∑ i, (x i)^2)/8) := by
  rw [majorant,← Real.exp_sum,← Real.exp_add,Finset.sum_sub_distrib,← Finset.sum_div]
  ring_nf

theorem integrable_majorant : Integrable (majorant (I := I)) := by
  have h : Integrable (fun t : ℝ => Real.exp (|t| - t^2/8)) := by
    refine ((integrable_exp_neg_mul_sq (show (0:ℝ) < 1/16 by norm_num)).const_mul
      (Real.exp 4)).mono' (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (|t| - 8),sq_abs t]
  exact Integrable.fintype_prod fun _ => h

end Separation

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
