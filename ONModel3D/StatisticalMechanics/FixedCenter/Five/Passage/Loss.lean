module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage.Telescope
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage.Response

/-! Sum the normalized prediction losses along the dyadic observation scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage

open MeasureTheory Finset
open Schedule (noise noise_pos noise_step noise_le_half noise_end level size copies)
variable {C D t b h Y L K M s X W H ε CL : ℝ} {R n J : ℕ} {Z f : ℝ → ℝ}

def totalLoss (J : ℕ) (Z : ℝ → ℝ) :=
  ∑ j ∈ range (J+1), Z (noise j) / (noise j)^2

theorem totalLoss_nonneg (J : ℕ) (hZ : ∀ σ, 0 ≤ Z σ) : 0 ≤ totalLoss J Z :=
  sum_nonneg fun _ _ => div_nonneg (hZ _) (sq_nonneg _)

theorem single_loss (hZ : ∀ σ, 0 ≤ Z σ) {j : ℕ} (hj : j ≤ J) :
    Z (noise j) / (noise j)^2 ≤ totalLoss J Z :=
  single_le_sum (f := fun i => Z (noise i) / (noise i)^2)
    (fun _ _ => div_nonneg (hZ _) (sq_nonneg _)) (mem_range.mpr (Nat.lt_succ_of_le hj))

theorem pair_loss (hZ : ∀ σ, 0 ≤ Z σ) {j : ℕ} (hj : j < J) :
    (Z (noise (j+1)) + Z (noise j)) / (noise (j+1))^2 ≤ 5 * totalLoss J Z := by
  have he := single_loss hZ hj.le
  have h₁ : Z (noise j) / (noise (j+1))^2 ≤ 4 * totalLoss J Z := by
    apply le_trans _ (mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 4 by norm_num))
    rw [← noise_step j,mul_pow]
    exact le_of_eq (by ring)
  rw [add_div]
  linarith only [h₁,single_loss (J := J) (j := j+1) hZ hj]

theorem final_loss (hZ : ∀ σ, 0 ≤ Z σ) :
    (noise J)⁻¹ * Z (noise J) ≤ noise J * totalLoss J Z := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (single_loss hZ (le_refl J)) (noise_pos J).le)
  have hp := noise_pos J
  exact le_of_eq (by field_simp)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage
end
