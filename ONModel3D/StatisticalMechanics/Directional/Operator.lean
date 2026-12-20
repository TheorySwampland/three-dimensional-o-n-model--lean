module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Weighted Hilbert–Schmidt bounds for a single step between finite
direction spaces, ising-ii/random.md, lines 36–58 and 86–91. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem operator_sq_le (p : ι → ℝ) (q : κ → ℝ) (K : ι → κ → ℝ) (f : κ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) :
    (∑ i, p i * (∑ j, q j * K i j * f j)^2) ≤
      (∑ i, p i * ∑ j, q j * (K i j)^2) * (∑ j, q j * (f j)^2) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hp i)
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun j _ => mul_nonneg (hq j) (sq_nonneg _))
    (fun j _ => mul_nonneg (hq j) (sq_nonneg _))
    (fun j _ => le_of_eq (by ring))

theorem operator_le (p : ι → ℝ) (q : κ → ℝ) (K : ι → κ → ℝ) (f : κ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hp₁ : ∑ i, p i = 1)
    {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hK : (∑ i, p i * ∑ j, q j * (K i j)^2) ≤ b^2)
    (hf : (∑ j, q j * (f j)^2) ≤ d^2) :
    (∑ i, p i * (∑ j, q j * K i j * f j)) ≤ b*d := by
  apply le_of_sq_le_sq _ (mul_nonneg hb hd)
  calc
    _ ≤ (∑ i, p i) * ∑ i, p i * (∑ j, q j * K i j * f j)^2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => hp i)
        (fun i _ => mul_nonneg (hp i) (sq_nonneg _)) (fun i _ => le_of_eq (by ring))
    _ ≤ (∑ i, p i * ∑ j, q j * (K i j)^2) * (∑ j, q j * (f j)^2) := by
      rw [hp₁, one_mul]
      exact operator_sq_le p q K f hp hq
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul hK hf (Finset.sum_nonneg fun j _ =>
        mul_nonneg (hq j) (sq_nonneg _)) (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Directional
