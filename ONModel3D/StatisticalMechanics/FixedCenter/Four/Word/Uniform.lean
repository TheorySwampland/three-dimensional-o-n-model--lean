module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Transport

/-! Uniform transport cost when the perturbation is bounded below only on the edges of a route. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open MeasureTheory PhaseDiagram

variable {V E : Type} [Fintype V] [Fintype E] (χ : E → XY.Charge V) {A B : E → ℝ}

theorem transport_bounded (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, A i ≤ B i)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) (p : XY.Charge V) (l : List (E × Bool))
    {m : ℕ} (hm : l.length ≤ m) (hgap : ∀ i ∈ l.map Prod.fst, A i + x ≤ B i) :
    XY.coefficient χ A p * (x / (2 * m)) ^ m ≤ XY.coefficient χ B (p * route χ l) := by
  classical
  have h₀ : 0 ≤ x / m := by positivity
  have h₁ : x / m / 2 ≤ 1 := by
    by_cases he : m = 0
    · simp [he]
    have hh : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), one_mul]
    exact (div_le_self hx hh).trans hx'
  have eq : x / (2 * m) = x / m / 2 := by ring
  rw [eq]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) h₁ hm)
    (XY.coefficient_nonneg χ hA p)).trans (transport χ hA h₀ p l ?_)
  intro i
  by_cases hi : i ∈ l.map Prod.fst
  · have h₂ : (l.map Prod.fst).count i ≤ m :=
      List.count_le_length.trans (by simpa using hm)
    refine le_trans (add_le_add_right ?_ _) (hgap i hi)
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₂) h₀).trans ?_
    by_cases he : m = 0
    · simpa [he] using hx
    rw [mul_div_cancel₀ _ (by exact_mod_cast he : (m : ℝ) ≠ 0)]
  rw [List.count_eq_zero_of_not_mem hi, Nat.cast_zero, zero_mul, add_zero]
  exact hB i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
