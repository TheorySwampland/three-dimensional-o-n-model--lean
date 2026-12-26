module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Budget.Rate

/-! Combine the retained term, the small-radius term and the angular tail.
The common polynomial factor is kept separate from the power of the shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Budget

private theorem combine {A B U T R X H L D p k P y : ℝ}
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hX : 0 ≤ X) (hk : 1 ≤ k) (hP : k ≤ P)
    (hu : p*U ≤ D*X) (ht : T ≤ L*X) (hr : R ≤ (L+1)*X) (hy : y ≤ X)
    (ha : A ≤ H*P*U + H*R) (hb : B ≤ H*k*y + H*T) :
    p*A+B+R ≤ (H*D + H*(L+1) + H + H*L + (L+1))*P*X := by
  have h₁ := hk.trans hP
  have h₂ := zero_le_one.trans hk
  have h₃ := zero_le_one.trans h₁
  have h₄ : R ≤ (L+1)*P*X := by
    rw [mul_right_comm (L+1) P]
    exact hr.trans (le_mul_of_one_le_right (by positivity) h₁)
  have h₅ : p*R ≤ (L+1)*P*X :=
    (mul_le_mul_of_nonneg_left h₄ hp).trans (mul_le_of_le_one_left (by positivity) hp')
  have h₆ : T ≤ L*P*X := by
    rw [mul_right_comm L P]
    exact ht.trans (le_mul_of_one_le_right (by positivity) h₁)
  have h₇ : k*y ≤ P*X := (mul_le_mul_of_nonneg_left hy h₂).trans
    (mul_le_mul_of_nonneg_right hP hX)
  linarith only [mul_le_mul_of_nonneg_left ha hp, hb, h₄,
    mul_le_mul_of_nonneg_left hu (mul_nonneg hH h₃), mul_le_mul_of_nonneg_left h₅ hH,
    mul_le_mul_of_nonneg_left h₆ hH, mul_le_mul_of_nonneg_left h₇ hH]

theorem scalar {D L H : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L) (hH : 0 < H) :
    ∃ B : ℝ, 0 < B ∧ ∀ {t n A F U T : ℝ} {m : ℕ} (K : ℕ),
      0 < t → t ≤ 1 → 0 ≤ n → 1 ≤ m → Real.exp (-(K:ℝ)) ≤ t^2 →
      U ≤ D*t^(0.3527:ℝ)*n → T ≤ L*t^2*n →
      A ≤ H*(1+(K:ℝ))^m*U +
        H*(√t)^(-(1.9999:ℝ))*(T + Real.exp (-(K:ℝ))*n) →
      F ≤ H*(1+(K:ℝ))*√t*n + H*T →
      (t^(-0.04745:ℝ))^(1-1.9999:ℝ)*A + F +
        (√t)^(-(1.9999:ℝ))*(T + Real.exp (-(K:ℝ))*n) ≤
        B*(1+(K:ℝ))^m*t^(0.40014:ℝ)*n := by
  refine ⟨H*D + H*(L+1) + H + H*L + (L+1), by positivity, ?_⟩
  intro t n A F U T m K ht ht' hn hm hK hu hT hA hF
  have hk : (1:ℝ) ≤ 1+(K:ℝ) := by simp
  have hm' : 1+(K:ℝ) ≤ (1+(K:ℝ))^m :=
    (pow_one _).symm.trans_le (pow_le_pow_right₀ hk hm)
  rw [mul_assoc _ (t ^ (0.40014:ℝ)) n]
  refine combine hH.le hL (by positivity) (penalty_le ht ht') (by positivity) hk hm'
    (U := U) (T := T) (D := D) (y := √t*n) ?_ ?_ ?_ ?_ ?_ ?_
  · refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
    rw [← mul_assoc, mul_left_comm _ D, mul_assoc D _ n]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (main_power ht ht') hn) hD
  · rw [mul_assoc] at hT
    exact hT.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (tail_power ht ht') hn) hL)
  · have he := add_le_add hT (mul_le_mul_of_nonneg_right hK hn)
    have hx := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (√t)^(-(1.9999:ℝ)))
    have hw := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (weighted_power ht ht') hn)
      (by positivity : 0 ≤ L+1)
    linarith only [hx,hw]
  · exact mul_le_mul_of_nonneg_right (small_power ht ht') hn
  · rwa [← mul_assoc H ((√t)^(-(1.9999:ℝ)))]
  · rwa [← mul_assoc (H*(1+(K:ℝ))) (√t)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Budget
end
