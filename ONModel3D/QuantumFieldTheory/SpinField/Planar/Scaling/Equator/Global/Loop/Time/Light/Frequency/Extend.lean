module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Signed

/-! # Extending the outer transfer interval of a displaced insertion -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (A X Y : E →L[ℂ] E) (odd : Bool) (m L : ℕ)

/-- The displaced insertion as the difference of the two coefficient sums. -/
theorem displaced_sum :
    displaced A X Y odd m L =
      (∑ j ∈ Finset.range (100*m+1), (test odd m).coeff j • (A^(L-j) * X * A^j * Y * A^L)) -
        (∑ j ∈ Finset.range (100*m+1),
          (phase odd * (test odd m).coeff j) • (A^L * Y * A^j * X * A^(L-j))) := by
  simp only [displaced, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum,
    smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]

/-- Additional steps on both ends act by multiplying by the same power on each side. -/
theorem displaced_add (h : 100*m ≤ L) (n : ℕ) :
    displaced A X Y odd m (L+n) = A^n * displaced A X Y odd m L * A^n := by
  have hsub (j : ℕ) (hj : j ∈ Finset.range (100*m+1)) : L+n-j = L-j+n := by
    have hjL := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans h
    omega
  rw [displaced_sum, displaced_sum]
  simp only [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [hsub j hj, add_comm (L-j) n, pow_add A n (L-j), pow_add A L n]
    simp only [mul_assoc]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [hsub j hj, pow_add A (L-j) n, add_comm L n, pow_add A n L]
    simp only [mul_assoc]

/-- The norm of the displaced insertion decreases with the outer transfer interval
once the interval contains the degree of the test polynomial. -/
theorem displaced_mono (hn : ‖A‖ ≤ 1) (h : 100*m ≤ L) {L' : ℕ} (hL : L ≤ L') :
    ‖displaced A X Y odd m L'‖ ≤ ‖displaced A X Y odd m L‖ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [displaced_add A X Y odd m L h n]
  have hp := Energy.contract_pow hn n
  calc
    _ ≤ ‖A^n * displaced A X Y odd m L‖ * ‖A^n‖ := norm_mul_le _ _
    _ ≤ ‖A^n * displaced A X Y odd m L‖ := mul_le_of_le_one_right (norm_nonneg _) hp
    _ ≤ ‖A^n‖ * ‖displaced A X Y odd m L‖ := norm_mul_le _ _
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hp

/-- For a two-step transfer, the coefficient sums use the corresponding
even powers of the one-step transfer. -/
theorem displaced_square :
    displaced (A^2) X Y odd m L =
      (∑ j ∈ Finset.range (100*m+1),
        (test odd m).coeff j • (A^(2*L-2*j) * X * A^(2*j) * Y * A^(2*L))) -
        (∑ j ∈ Finset.range (100*m+1),
          (phase odd * (test odd m).coeff j) • (A^(2*L) * Y * A^(2*j) * X * A^(2*L-2*j))) := by
  simp only [displaced_sum, ← pow_mul, Nat.mul_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
