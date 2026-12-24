module

public import ONModel3D.StatisticalMechanics.ExternalField.Separation.Tail
public import ONModel3D.StatisticalMechanics.PhaseDiagram.LaplaceUnique
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Averaging penalized exponentials over a Gaussian linear term. The
penalty is the logarithm of the Gaussian average, so a centered weight
returns a constant and a shifted weight returns a pure exponential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open MeasureTheory
open PhaseDiagram

namespace Separation

variable {I X : Type*} [Fintype I] [TopologicalSpace X] [CompactSpace X] {s : ℝ}

/-- The factor `exp (- l ∑ F_i²)`. -/
def damping (F : I → C(X,ℝ)) (l : ℝ) : C(X,ℝ) :=
  ⟨fun p => Real.exp (-(l * ∑ i, (F i p)^2)),by fun_prop⟩

/-- Exponential with linear coefficients `x` and common penalty `l`. -/
def penalized (F : I → C(X,ℝ)) (l : ℝ) (x : I → ℝ) : C(X,ℝ) := Laplace.test F x * damping F l

theorem penalized_apply (F : I → C(X,ℝ)) (l : ℝ) (x : I → ℝ) (p : X) :
    penalized F l x p = Real.exp (∑ i, (x i * F i p - l * (F i p)^2)) := by
  simp only [penalized,ContinuousMap.mul_apply,Laplace.test_apply,damping,ContinuousMap.coe_mk]
  rw [← Real.exp_add,Finset.sum_sub_distrib,Finset.mul_sum,sub_eq_add_neg]

theorem continuous_penalized (F : I → C(X,ℝ)) (l : ℝ) : Continuous (penalized F l) := by
  have h : Continuous (Laplace.test F) :=
    NormedSpace.exp_continuous.comp (Laplace.exponent F).continuous
  exact h.mul continuous_const

theorem norm_penalized_le {F : I → C(X,ℝ)} (hF : ∀ i p, |F i p| ≤ 1) {l : ℝ} (hl : 0 ≤ l)
    (x : I → ℝ) : ‖penalized F l x‖ ≤ Real.exp (∑ i, |x i|) := by
  refine (ContinuousMap.norm_le _ (Real.exp_pos _).le).mpr fun p => ?_
  rw [penalized_apply,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun i _ => ?_)
  have h : x i * F i p ≤ |x i| := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hF i p))
  linarith [mul_nonneg hl (sq_nonneg (F i p))]

theorem bell_mul_penalized (F : I → C(X,ℝ)) (hs : s ≠ 0) (x y : I → ℝ) (p : X) :
    bell s (x-y) * penalized F (1/(2*s)) x p =
      bell s (x - fun i => y i + F i p / s) * Laplace.test F y p := by
  rw [bell,bell,penalized_apply,Laplace.test_apply,← Real.exp_add,← Real.exp_add,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine congrArg Real.exp (Finset.sum_congr rfl fun i _ => ?_)
  simp only [Pi.sub_apply]
  field_simp
  ring

theorem integral_penalized {F : I → C(X,ℝ)} (hF : ∀ i p, |F i p| ≤ 1) (hs : 1 ≤ s)
    (y : I → ℝ) :
    (∫ x : I → ℝ, bell s (x-y) • penalized F (1/(2*s)) x) = mass I s • Laplace.test F y := by
  have hp : 0 < s := zero_lt_one.trans_le hs
  have hi := integrable_bell_mul (A := 1) (continuous_penalized F (1/(2*s))) hs (fun x => by
    rw [one_mul]; exact norm_penalized_le hF (by positivity) x) y
  ext p
  have he := (ContinuousMap.evalCLM ℝ p).integral_comp_comm hi
  simp only [ContinuousMap.evalCLM_apply,ContinuousMap.smul_apply,smul_eq_mul] at he
  rw [← he,ContinuousMap.smul_apply,smul_eq_mul]
  simp only [bell_mul_penalized F hp.ne',integral_mul_const]
  rw [mass_shift]

/-- Any continuous functional passes through the average. -/
theorem integral_functional {F : I → C(X,ℝ)} (hF : ∀ i p, |F i p| ≤ 1) (hs : 1 ≤ s)
    (L : C(X,ℝ) →L[ℝ] ℝ) (y : I → ℝ) :
    (∫ x : I → ℝ, bell s (x-y) * L (penalized F (1/(2*s)) x)) =
      mass I s * L (Laplace.test F y) := by
  have hp : 0 < s := zero_lt_one.trans_le hs
  have hi := integrable_bell_mul (A := 1) (continuous_penalized F (1/(2*s))) hs (fun x => by
    rw [one_mul]; exact norm_penalized_le hF (by positivity) x) y
  have he := L.integral_comp_comm hi
  simpa only [integral_penalized hF hs,map_smul,smul_eq_mul] using he

end Separation

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
