module

public import ONModel3D.StatisticalMechanics.Susceptibility.Removal.Pair

/-! The signed form of bond.md (3). Pairing is resolved before summing
the signed terminal weights, so no sign assumption on the test is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Removal

open MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian
open Bridge
open Chain (variance spread integrable_end)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  {g : Bridge.Graph I E} {q : I → ℝ}

omit [DecidableEq I] in
theorem variance_eq (g : Bridge.Graph I E) (f q : I → ℝ) :
    variance g f q = ∑ x, ∑ y, f x * f y * response g q x y := by
  simp only [variance, spread, Finset.mul_sum, mul_assoc]

theorem self (hq : 0 ≤ q) (f : I → ℝ) (a : I) : Bond.change g q f a a = 0 := by
  rw [Bond.change, response_self g hq, variance_eq, sub_eq_zero]
  simp only [four_self hq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem integral_variance (hq : 0 ≤ q) (f : I → ℝ) (a b : I) :
    (∫ t, variance g f (t 0) ∂Marked.law g q a b) =
      ∑ x, ∑ y, f x * f y * ∫ t, response g (t 0) x y ∂Marked.law g q a b := by
  have hi (x y : I) : Integrable (fun t => f x * f y * response g (t 0) x y)
      (Marked.law g q a b) :=
    (integrable_end g hq a b (continuous_response g x y)).const_mul _
  simp only [variance_eq]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ (fun y _ => hi x y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => hi x y)]
  exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _

theorem contraction (hq : 0 ≤ q) (f : I → ℝ) (a b : I) :
    2 * (∫ t, variance g f (t 0) ∂Marked.law g q a b) =
      2 * (∑ x, ∑ y, f x * f y * Bond.four g q a x b y) - Bond.same g q f a b := by
  have he :
      (∑ x, ∑ y, f x * f y * Bond.four g q a y b x) =
      (∑ x, ∑ y, f x * f y * Bond.four g q a x b y) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [mul_comm (f y)]
  rw [integral_variance hq, two_mul (∑ x, ∑ y, f x * f y * Bond.four g q a x b y),
    Bond.same]
  nth_rw 2 [← he]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [mul_left_comm, pair hq]
  ring

theorem formula (hq : 0 ≤ q) (f : I → ℝ) (a b : I) :
    2 * Bond.change g q f a b - Bond.same g q f a b =
      2 * ((∫ t, variance g f (t 0) ∂Marked.law g q a b) -
        response g q a b * variance g f q) := by
  rw [Bond.change]
  linarith only [contraction hq f a b (g := g)]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Removal
end
