module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Sum

/-! Uniform constants for the summed radius estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open Real

theorem coefficients {C : ℝ} (hC : 0 < C) (D l : ℝ) (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (K : ℕ) {r A T M : ℝ}, 0 < r → r ≤ 1 → 0 ≤ A → 0 ≤ T → 0 ≤ M →
      exp (2*D) ^ 2 * (gain C l m K * A + 2*r^(-l)*T + 2*r^(-l)*decay D K*M) ≤
        B * (1+(K:ℝ)) ^ (4*(m+1)) * A + B*r^(-l)*(T + exp (-(K:ℝ))*M) ∧
      exp (2*D) ^ 2 * (0*A + 4*C*r*T + 4*C*r*(1+(K:ℝ))*M) ≤
        B * (1+(K:ℝ)) * r * M + B*T := by
  let H := exp (2*D) ^ 2
  let U := exp (D^2 / 2 * exp 1)
  let L := multiplier C l m ^ 2
  let B := H*L + H*2 + H*2*U + H*4*C
  have hh : 0 < H := by unfold H; positivity
  have hu : 0 < U := exp_pos _
  have hL : 0 ≤ L := sq_nonneg _
  have ha : H*L ≤ B := by unfold B; linarith only [hh, mul_pos hh hu, mul_pos hh hC]
  have hb : H*2 ≤ B := by unfold B; linarith only [mul_nonneg hh.le hL, mul_pos hh hu, mul_pos hh hC]
  have hc : H*2*U ≤ B := by unfold B; linarith only [hh, mul_nonneg hh.le hL, mul_pos hh hC]
  have hd : H*4*C ≤ B := by unfold B; linarith only [hh, mul_nonneg hh.le hL, mul_pos hh hu]
  refine ⟨B, lt_of_lt_of_le (by positivity) hb, fun K r A T M hr hr' hA hT hM => ?_⟩
  constructor
  · have hg : gain C l m K = L * (1+(K:ℝ)) ^ (4*(m+1)) := by
      rw [gain, mul_pow, ← pow_mul, show 2*(m+1)*2 = 4*(m+1) by ring]
    refine le_trans (b := H*L * (1+(K:ℝ)) ^ (4*(m+1)) * A + H*2*r^(-l)*T +
      H*2*U*r^(-l)*(exp (-(K:ℝ))*M)) ?_ ?_
    · rw [hg, decay]
      unfold H U
      exact le_of_eq (by ring)
    rw [mul_add (B*r^(-l)), ← add_assoc]
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) hA)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity)) hT))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity))
  · refine le_trans (b := H*4*C*(1+(K:ℝ))*r*M + H*4*C*r*T) ?_ ?_
    · unfold H
      exact le_of_eq (by ring)
    have hd' := (mul_le_of_le_one_right (by positivity : 0 ≤ H*4*C) hr').trans hd
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd (by positivity)) hr.le) hM)
      (mul_le_mul_of_nonneg_right hd' hT)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
