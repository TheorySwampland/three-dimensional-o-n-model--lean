module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Oppositely oriented overlaps in kelvin/exclusion.md (7)–(8).
After centering both triples at the common singular term, the linear
part is a sum of second differences. The remainder is quadratic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top

def opposite (A B : ℕ → ℝ) : ℝ :=
  2 * (A 1 * B 1 + B 1 * A 1) - (A 0 * B 2 + B 0 * A 2) - (A 2 * B 0 + B 2 * A 0)

variable {A B : ℕ → ℝ} {U V c M : ℝ}

theorem opposite_bound (ha : ∀ i, i ≤ 2 → |A i - c| ≤ M)
    (hb : ∀ i, i ≤ 2 → |B i - c| ≤ M)
    (hA : 2 * A 1 - A 0 - A 2 = U) (hB : 2 * B 1 - B 0 - B 2 = V) :
    |opposite A B - 2 * c * (U + V)| ≤ 8 * M ^ 2 := by
  have prod (i j : ℕ) (hi : i ≤ 2) (hj : j ≤ 2) :
      |(A i - c) * (B j - c)| ≤ M ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (ha i hi) (hb j hj) (abs_nonneg _) ((abs_nonneg _).trans (ha i hi))
  have h₀ := abs_le.mp (prod 0 2 (by decide) le_rfl)
  have h₁ := abs_le.mp (prod 1 1 (by decide) (by decide))
  have h₂ := abs_le.mp (prod 2 0 le_rfl (by decide))
  rw [opposite, ← hA, ← hB, abs_le]
  constructor
  · linarith only [h₀.2, h₁.1, h₂.2]
  · linarith only [h₀.1, h₁.2, h₂.1]

theorem opposite_lower {d : ℕ} (hd : 0 < d) {K L : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    (ha : ∀ i, i ≤ 2 → |A i - c| ≤ M) (hb : ∀ i, i ≤ 2 → |B i - c| ≤ M)
    (hA : 2 * A 1 - A 0 - A 2 = 2 / (d : ℝ) * K)
    (hB : 2 * B 1 - B 0 - B 2 = 2 / (d : ℝ) * L) (hc : 0 ≤ c) :
    8 / (d : ℝ) * c - 8 * M ^ 2 ≤ opposite A B := by
  have h : 8 / (d : ℝ) * c ≤ 2 * c * (2 / (d : ℝ) * K + 2 / (d : ℝ) * L) := by
    rw [← mul_add]
    calc
      _ = 2 * c * (2 / (d : ℝ) * (1 + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add hK hL)
          (div_nonneg zero_le_two (Nat.cast_pos.mpr hd).le))
        (mul_nonneg zero_le_two hc)
  linarith only [h, (abs_le.mp (opposite_bound ha hb hA hB)).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top
end
