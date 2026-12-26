module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Statement

/-! Choice of the frequency and source scales from `centerstep/band.md`.
A constant factor in the source scale makes the Gaussian square estimate valid
throughout `0 < t ≤ 1`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band

private def cutoff : ℝ := (4 - 2*r) / (2+r)
private def power : ℝ := 4 / (2+r)

variable {K t B : ℝ}

private theorem match_mass (hK : 1 ≤ K) (ht : 0 < t) :
    (K ^ 2 * t ^ power) ^ (2-r) = (K ^ (2-r) * t ^ cutoff) ^ 2 := by
  have hK' : 0 ≤ K := zero_le_one.trans hK
  rw [Real.mul_rpow (sq_nonneg _) (by positivity), mul_pow,
    ← Real.rpow_two K, ← Real.rpow_mul hK', ← Real.rpow_mul ht.le,
    ← Real.rpow_two (K ^ (2-r)), ← Real.rpow_two (t ^ cutoff),
    ← Real.rpow_mul hK', ← Real.rpow_mul ht.le,
    mul_comm (2 : ℝ) (2-r), show power * (2-r) = cutoff * 2 by norm_num [power, cutoff, r]]

private theorem smallness (hK : 1 ≤ K) (hB : 0 < B) (hle : 4 * B ≤ K)
    (ht : 0 < t) (ht' : t ≤ 1) :
    4 * B ^ 2 * t ^ 2 * ((K ^ (2-r) * t ^ cutoff) ^ 2)⁻¹ ^ 2 ≤ 1 / 2 := by
  have hK' : K ≤ (K ^ (2-r)) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_mul (zero_le_one.trans hK)]
    exact Real.self_le_rpow_of_one_le hK (by norm_num [r])
  have ht'' : t ≤ (t ^ cutoff) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_mul ht.le]
    exact (Real.rpow_one t).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge ht ht' (by norm_num [cutoff, r]))
  have hm : 4 * B * t ≤ (K ^ (2-r) * t ^ cutoff) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul (hle.trans hK') ht'' ht.le (sq_nonneg _)
  have hm' := pow_le_pow_left₀ (by positivity) hm 2
  have hk : 0 < K := zero_lt_one.trans_le hK
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (B*t)]

private theorem trace_power (hK : 1 ≤ K) (ht : 0 < t) :
    t ^ 2 / (K ^ (2-r) * t ^ cutoff) ≤ t ^ (4*r / (2+r)) := by
  have hl : 1 ≤ K ^ (2-r) := Real.one_le_rpow hK (by norm_num [r])
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity : 0 < t ^ cutoff)
    (le_mul_of_one_le_left (by positivity) hl)).trans_eq ?_
  rw [← Real.rpow_two, ← Real.rpow_sub ht, show 2-cutoff = 4*r / (2+r) by norm_num [cutoff, r]]

/-- Balance the chessboard error `τ ^ r` against the square trace cost `t^2 / ρ`. -/
theorem exists_scale {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ τ ρ : ℝ, 0 < τ ∧ 0 < ρ ∧ τ ^ (2-r) = ρ ^ 2 ∧
        4 * B ^ 2 * t ^ 2 * (ρ ^ 2)⁻¹ ^ 2 ≤ 1 / 2 ∧
        ∀ V R : ℝ, 0 ≤ V → R ≤ 109 * V / ρ →
          2 * (A * (τ ^ r * V)) + 4 * B ^ 2 * t ^ 2 * R ≤ C * t ^ (4*r / (2+r)) * V := by
  let K := 1 + 4 * B
  have hk : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hK := zero_lt_one.trans_le hk
  refine ⟨2*A*(K ^ 2) ^ r + 4*B ^ 2*109, by positivity, fun t ht ht' =>
    ⟨K ^ 2 * t ^ power, K ^ (2-r) * t ^ cutoff, by positivity, by positivity, match_mass hk ht,
      smallness hk hB (le_add_of_nonneg_left zero_le_one) ht ht', fun V R hV hR => ?_⟩⟩
  rw [Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_mul ht.le,
    show power * r = 4*r / (2+r) by norm_num [power, r]]
  have h : t ^ 2 * R ≤ 109 * V * t ^ (4*r / (2+r)) := by
    refine (mul_le_mul_of_nonneg_left hR (sq_nonneg _)).trans ?_
    rw [← mul_div_assoc, mul_comm (t ^ 2), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (trace_power hk ht) (by positivity)
  rw [mul_assoc (4*B ^ 2)]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 * B ^ 2)) _).trans_eq
    (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band
end
