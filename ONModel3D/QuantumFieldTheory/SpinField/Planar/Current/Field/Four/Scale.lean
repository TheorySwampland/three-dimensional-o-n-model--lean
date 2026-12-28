module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four.Word

/-! A common dyadic subdivision makes the sum of fourth powers of the
child time scales a contraction. The multiplicative excess of the
positive-field charge is held fixed throughout the subdivision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four

open NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)

variable {ν : State} {δ A B D h : ℝ}

def price (ν : State) (B : ℝ) (i : ℕ) := B * amplitude ν (2^i)

def scale (ν : State) (B : ℝ) (i : ℕ) := ((2:ℝ)^i)^3 * price ν B i

def excess (ν : State) (h : ℝ) (j : ℕ) :=
  Real.sqrt (Charge.axial (state h) (2^j)) / amplitude ν (2^j)

theorem price_pos (hν : IsFreeBoundaryState betaChi ν) (hB : 0 < B) (i : ℕ) :
    0 < price ν B i := mul_pos hB (amplitude_pos hν _)

theorem scale_pos (hν : IsFreeBoundaryState betaChi ν) (hB : 0 < B) (i : ℕ) :
    0 < scale ν B i := mul_pos (by positivity) (price_pos hν hB i)

theorem one_le_excess (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h) (j : ℕ) :
    1 ≤ excess ν h j := (one_le_div (amplitude_pos hν _)).mpr
      (Real.sqrt_le_sqrt (Trail.neutral_lower hν hh _))

theorem scale_excess (hν : IsFreeBoundaryState betaChi ν) (h : ℝ) (j : ℕ) :
    scale ν (excess ν h j) j = Trail.clock (2^j) h := by
  rw [scale,price,excess,div_mul_cancel₀ _ (amplitude_pos hν _).ne',
    Trail.clock,Nat.cast_pow,Nat.cast_two]

theorem price_bound (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h) {j : ℕ}
    (hp : Trail.Peak ν h j) (i : ℕ) (hi : i ≤ j) :
    Real.sqrt (Charge.axial (state h) (2^i)) ≤ price ν (excess ν h j) i := by
  rw [price,← div_le_iff₀ (amplitude_pos hν _),excess,amplitude,amplitude,
    ← Real.sqrt_div (Trail.axial_pos hν hh _).le,
    ← Real.sqrt_div (Trail.axial_pos hν hh _).le]
  exact Real.sqrt_le_sqrt (hp i hi)

def cost (k : ℕ) := (8:ℝ)^4 * (3 * 2^(k+1))^3

theorem contraction (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) :
    ∃ k : ℕ, 0 < k ∧ ∀ B : ℝ, 0 < B → ∀ i : ℕ,
      cost k * scale ν B i ^ 4 ≤ (1/2) * scale ν B (i+k) ^ 4 := by
  obtain ⟨D,hD,hd⟩ := Split.records hν hδ hA hy
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1 + 2*8^4*216*D^4)
    (by norm_num : (1:ℝ) < 2)
  have hk₁ : 0 < k := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,pow_zero] at hk
    exact hk.not_ge (le_add_of_nonneg_right (by positivity))
  refine ⟨k,hk₁,fun B hB i => ?_⟩
  have ht := hd (i+k) (2^i) (one_le_pow₀ one_le_two)
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Real.rpow_two,Nat.cast_pow,Nat.cast_pow,Nat.cast_two,pow_add,
    mul_div_cancel_left₀ _ (by positivity)] at ht
  have hl : scale ν B i ≤ D / 2^k * scale ν B (i+k) := by
    rw [scale,scale,price,price,pow_add]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hB.le)
      (by positivity)).trans_eq (by field_simp)
  have he : cost k * (D/2^k)^4 ≤ 1/2 := by
    unfold cost
    rw [pow_succ (2:ℝ) k]
    field_simp
    linarith only [hk]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (scale_pos hν hB i).le hl 4) (by unfold cost; positivity)).trans ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four
end
