module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Shell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Merge

/-! The larger weights of one dyadic shell. They pay for two lengths in a given order, and
their sums over a tube stay of the order of the logarithm of its shape. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube

open Finset

/-- The extra weight of the shell `j` at the distance `m`, in units of the lattice. -/
def extra (P j m : ℕ) : ℝ :=
  (if m < 2 * (2 ^ j * P) ∧ (j = 0 ∨ 2 ^ j * P ≤ m) then (m : ℝ)⁻¹ else 0) +
    if 2 ^ j * P ≤ m then ((2 ^ j * P : ℕ) : ℝ) * ((m : ℝ) ^ 2)⁻¹ else 0

theorem extra_nonneg (P j m : ℕ) : 0 ≤ extra P j m := by
  rw [extra]
  split_ifs <;> positivity

/-- The weight of the shell `j`. -/
def heavy (r A : ℝ) (P j m : ℕ) : ℝ := r⁻¹ * ((m : ℝ)⁻¹ + A * extra P j m)

theorem heavy_ge {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (P j m : ℕ) : (r * m)⁻¹ ≤ heavy r A P j m := by
  rw [heavy, mul_inv]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hA (extra_nonneg _ _ _)))
    (inv_nonneg.mpr hr.le)

/-- Two lengths in a given order are paid by the shell of the shorter one. -/
theorem heavy_gain {r A : ℝ} (hr : 0 < r) (hA : 0 < A) {P n m m' : ℕ} (hP : 1 ≤ P) (hm : 1 ≤ m)
    (hmm : m ≤ m') (hn : m < 2 ^ n * P) :
    ∃ j ∈ range (n + 1), (r * m')⁻¹ ^ 2 ≤ 2 / A ^ 2 * (heavy r A P j m * heavy r A P j m') := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm0' : (0 : ℝ) < m' := by exact_mod_cast hm.trans hmm
  have hc : (m : ℝ) ≤ m' := by exact_mod_cast hmm
  have hb (j m : ℕ) : r⁻¹ * (A * extra P j m) ≤ heavy r A P j m := by
    rw [heavy]
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  suffices h : ∃ j ∈ range (n + 1), ((m' : ℝ) ^ 2)⁻¹ ≤ 2 * (extra P j m * extra P j m') by
    obtain ⟨j, hj, h⟩ := h
    refine ⟨j, hj, ?_⟩
    have h1 : r⁻¹ * (A * extra P j m) * (r⁻¹ * (A * extra P j m')) ≤
        heavy r A P j m * heavy r A P j m' :=
      mul_le_mul (hb _ _) (hb _ _) (mul_nonneg (by positivity) (mul_nonneg hA.le (extra_nonneg _ _ _)))
        ((mul_nonneg (by positivity) (mul_nonneg hA.le (extra_nonneg _ _ _))).trans (hb _ _))
    calc (r * m')⁻¹ ^ 2 = r⁻¹ ^ 2 * ((m' : ℝ) ^ 2)⁻¹ := by rw [mul_inv, mul_pow, inv_pow (m' : ℝ)]
      _ ≤ r⁻¹ ^ 2 * (2 * (extra P j m * extra P j m')) := by gcongr
      _ = 2 / A ^ 2 * (r⁻¹ * (A * extra P j m) * (r⁻¹ * (A * extra P j m'))) := by field_simp
      _ ≤ _ := by gcongr
  have hinv : (m' : ℝ)⁻¹ * (m' : ℝ)⁻¹ = ((m' : ℝ) ^ 2)⁻¹ := by rw [sq, mul_inv]
  have hle : (m' : ℝ)⁻¹ ≤ (m : ℝ)⁻¹ := inv_anti₀ hm0 hc
  have h0 (P : ℕ) (m : ℕ) : (0 : ℝ) ≤ if P ≤ m then (P : ℝ) * ((m : ℝ) ^ 2)⁻¹ else 0 := by
    split_ifs <;> positivity
  have h0' (p : Prop) [Decidable p] (m : ℕ) : (0 : ℝ) ≤ if p then (m : ℝ)⁻¹ else 0 := by
    split_ifs <;> positivity
  by_cases hmP : m < P
  · refine ⟨0, by simp, ?_⟩
    have h1 : (m : ℝ)⁻¹ ≤ extra P 0 m := by
      rw [extra, ite_eq_left ⟨by simp; omega, .inl rfl⟩]
      exact le_add_of_nonneg_right (h0 _ _)
    by_cases h2 : m' < 2 * P
    · have h3 : (m' : ℝ)⁻¹ ≤ extra P 0 m' := by
        rw [extra, ite_eq_left ⟨by simpa using h2, .inl rfl⟩]
        exact le_add_of_nonneg_right (h0 _ _)
      have h4 := mul_le_mul (hle.trans h1) h3 (by positivity) (extra_nonneg _ _ _)
      rw [hinv] at h4
      nlinarith [extra_nonneg P 0 m, extra_nonneg P 0 m', mul_nonneg (extra_nonneg P 0 m) (extra_nonneg P 0 m')]
    · have h3 : (P : ℝ) * ((m' : ℝ) ^ 2)⁻¹ ≤ extra P 0 m' := by
        have : 2 ^ 0 * P ≤ m' := by simp; omega
        have hP0 : ((2 ^ 0 * P : ℕ) : ℝ) = P := by simp
        rw [extra, ite_eq_left this, hP0]
        exact le_add_of_nonneg_left (h0' _ _)
      have h4 := mul_le_mul h1 h3 (by positivity) (extra_nonneg _ _ _)
      have h5 : ((m' : ℝ) ^ 2)⁻¹ ≤ (m : ℝ)⁻¹ * (P * ((m' : ℝ) ^ 2)⁻¹) := by
        rw [← mul_assoc]
        refine le_mul_of_one_le_left (by positivity) ?_
        rw [inv_mul_eq_div, one_le_div hm0]
        exact_mod_cast hmP.le
      nlinarith [mul_nonneg (extra_nonneg P 0 m) (extra_nonneg P 0 m')]
  · rcases cover P n m (not_lt.mp hmP) with ⟨j, hj, h1, h2⟩ | h1
    · refine ⟨j, by simp; omega, ?_⟩
      have h3 : (m : ℝ)⁻¹ ≤ extra P j m := by
        rw [extra, ite_eq_left ⟨h2, .inr h1⟩]
        exact le_add_of_nonneg_right (h0 _ _)
      have h4 : ((2 ^ j * P : ℕ) : ℝ) * ((m' : ℝ) ^ 2)⁻¹ ≤ extra P j m' := by
        rw [extra, ite_eq_left (h1.trans hmm)]
        exact le_add_of_nonneg_left (h0' _ _)
      have h5 := mul_le_mul h3 h4 (by positivity) (extra_nonneg _ _ _)
      have h6 : ((m' : ℝ) ^ 2)⁻¹ ≤ 2 * ((m : ℝ)⁻¹ * (((2 ^ j * P : ℕ) : ℝ) * ((m' : ℝ) ^ 2)⁻¹)) := by
        rw [← mul_assoc, ← mul_assoc]
        refine le_mul_of_one_le_left (by positivity) ?_
        rw [mul_assoc, inv_mul_eq_div, ← mul_div_assoc, one_le_div hm0]
        exact_mod_cast h2.le
      linarith
    · omega

variable {s : Fin 3 → Finset ℤ} {p n : ℕ}

/-- The sum of the weight of a shell over a tube. -/
theorem heavy_sum (h : IsTube s p n) (x : Fin 3 → ℤ) {r A : ℝ} (hr : 0 < r)
    (hAn : A ≤ n + 1) {P : ℕ} (hP : 1 ≤ P) (hPp : P ≤ p) (j : ℕ) :
    ∑ y ∈ Fintype.piFinset s, heavy r A P j (gap x y) ≤ r⁻¹ * (600 * (n + 1) * (p : ℝ) ^ 2) := by
  have hj : 1 ≤ 2 ^ j * P := Nat.mul_pos (by positivity) hP
  have h1 : ∑ y ∈ Fintype.piFinset s, extra P j (gap x y) ≤ 294 * (p : ℝ) ^ 2 := by
    simp only [extra, sum_add_distrib]
    have h2 := tail_le h x hj
    have h3 : ∑ y ∈ Fintype.piFinset s, (if gap x y < 2 * (2 ^ j * P) ∧
        (j = 0 ∨ 2 ^ j * P ≤ gap x y) then ((gap x y : ℕ) : ℝ)⁻¹ else 0) ≤ 288 * (p : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have h4 := ball_le s x (2 * P)
        have h5 : (P : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := by gcongr
        push_cast at h4
        simp only [pow_zero, one_mul, true_or, and_true]
        linarith
      · have h4 := shell_le h x hj
        have h5 : ∀ y, (gap x y < 2 * (2 ^ j * P) ∧ (j = 0 ∨ 2 ^ j * P ≤ gap x y)) ↔
            (2 ^ j * P ≤ gap x y ∧ gap x y < 2 * (2 ^ j * P)) := fun y => by
          simp only [hj0.ne', false_or]
          exact and_comm
        simp only [h5]
        linarith [sq_nonneg (p : ℝ)]
    linarith
  simp only [heavy, ← mul_sum, sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr.le)
  have h2 := tube_le h x
  have h3 := mul_le_mul hAn h1 (sum_nonneg fun y _ => extra_nonneg _ _ _) (by positivity)
  have h4 : (0 : ℝ) ≤ (n + 1) * (p : ℝ) ^ 2 := by positivity
  nlinarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube
end
