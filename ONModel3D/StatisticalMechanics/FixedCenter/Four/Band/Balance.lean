module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Band.Local

/-! The balance in `response/entropy.md` (1). Write d=t^harmonic for the
entropy scale. The first replica uses the frequency d^(1/2−α), multiplied
by a constant to keep the source admissible throughout the unit interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Band

private def frequency : ℝ := harmonic * (1/2-alpha)
private def power : ℝ := 2/(2-r)

variable {p t A B L : ℝ}

private theorem power_mass (hp : 0 < p) : (p ^ power) ^ (2-r) = p ^ 2 := by
  rw [← Real.rpow_mul hp.le, power, div_mul_cancel₀ _ (by norm_num [r] : 2-r ≠ 0),
    Real.rpow_two]

private theorem power_first : frequency * (power*r) = harmonic := by
  norm_num [frequency, power, harmonic, eta, alpha, Q, r]

private theorem power_second : 2 + frequency * decay = harmonic := by
  norm_num [frequency, decay, harmonic, eta, alpha, Q]

private theorem power_source : frequency * growth ≤ 2 := by
  norm_num [frequency, growth, decay, harmonic, eta, alpha, Q]

private theorem admissible (hA : 0 < A) (hB : 0 < B) (ht : 0 < t) (ht' : t ≤ 1) :
    B*t^2 ≤ radius A ((1+240*A*B)*t^frequency) := by
  let K := 1+240*A*B
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  rw [radius, le_inv_mul_iff₀ (by positivity), ← mul_assoc, Real.mul_rpow (by positivity)
    (by positivity), ← Real.rpow_mul ht.le, ← Real.rpow_two]
  exact mul_le_mul ((le_add_of_nonneg_left zero_le_one).trans
    (Real.self_le_rpow_of_one_le hK growth_lower))
    (Real.rpow_le_rpow_of_exponent_ge ht ht' power_source) (by positivity) (by positivity)

theorem balance (hA : 0 < A) (hB : 0 < B) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ p τ : ℝ, 0 < p ∧ 0 < τ ∧ τ^(2-r) = p^2 ∧ B*t^2 ≤ radius A p ∧
        A*τ^r + B*t^2*(L*p^decay) = C*t^harmonic := by
  let K := 1+240*A*B
  have hK : 0 < K := by unfold K; positivity
  refine ⟨A*K^(power*r) + B*L*K^decay, by positivity, fun t ht ht' => ?_⟩
  let p := K*t^frequency
  have hp : 0 < p := by unfold p; positivity
  refine ⟨p, p^power, hp, by positivity, power_mass hp, admissible hA hB ht ht', ?_⟩
  have h₁ : (p^power)^r = K^(power*r)*t^harmonic := by
    rw [← Real.rpow_mul hp.le]
    unfold p
    rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul ht.le, power_first]
  have h₂ : t^2*p^decay = K^decay*t^harmonic := by
    unfold p
    rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul ht.le, mul_left_comm,
      ← Real.rpow_two, ← Real.rpow_add ht, power_second]
  rw [h₁]
  linarith only [congrArg (fun x => B*L*x) h₂]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Band
end
