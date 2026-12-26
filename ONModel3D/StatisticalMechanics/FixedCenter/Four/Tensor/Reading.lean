module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor.Column

/-! A sign vector is independent across distinct slots. Allow different
vectors on the two sides of this second-moment identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor

open Finset Function Large.Wick
open Stiffness.Predict (dot read lifted lift avg rms state Bessel Fits coordinate)
open scoped ComplexConjugate

variable {τ κ Ω : Type*} [Fintype κ]

open Stiffness.Predict (reading sign avg_dot_sq avg_const avg_eval_mul avg_nonneg)

variable [Fintype τ] [DecidableEq τ] [DecidableEq κ]
  {S : Finset τ} {u : τ → κ → ℝ}

theorem reading_bound (hu : ∀ a, ∑ k, u a k^2 ≤ 1) {a b : τ} (hab : a ≠ b)
    (y : Column τ κ) {f : κ → ℝ} (hf : ∑ k, f k ^ 2 ≤ 1) :
    avg (fun σ => read (reading S u σ) (y.image f) a ^ 2 *
      read (reading S u σ) (y.image f) b ^ 2) ≤ y.radius a ^ 2 * y.radius b ^ 2 := by
  let g (a : τ) (s : κ → ℤˣ) : ℝ :=
    if a ∈ S then dot (y.image f a) (sign s) ^ 2 else dot (y.image f a) (u a) ^ 2
  have hg (a : τ) (σ : τ → κ → ℤˣ) : read (reading S u σ) (y.image f) a ^ 2 = g a (σ a) := by
    simp only [Stiffness.Predict.read, reading, g, dot, mul_comm _ (y.image f a _)]
    split <;> rfl
  have hg₀ (a : τ) (s : κ → ℤˣ) : 0 ≤ g a s := by
    unfold g
    split <;> positivity
  have hg₁ (a : τ) : avg (g a) ≤ y.radius a ^ 2 := by
    by_cases ha : a ∈ S
    · simp only [g, ha, ite_true, avg_dot_sq]
      exact y.image_le hf a
    · simp only [g, ite_eq_right ha, avg_const]
      exact (sum_mul_sq_le_sq_mul_sq univ (y.image f a) (u a)).trans
        ((mul_le_mul (y.image_le hf a) (hu a) (sum_nonneg fun _ _ => sq_nonneg _)
          (sq_nonneg _)).trans_eq (mul_one _))
  simp only [hg]
  rw [avg_eval_mul hab]
  exact mul_le_mul (hg₁ a) (hg₁ b) (avg_nonneg (hg₀ b)) (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor
end
