module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Round.Threshold
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Round.Condition

/-! The sampling exponent includes half the entrance exponent. The
effective information exponent is nonincreasing throughout the scan. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round

variable {a : ℝ}

theorem first_freq (a : ℝ) : (program a 0).D = 0 := by
  change (first a).D = 0
  unfold first
  split <;> rfl

namespace Shape

variable (h : Shape a)
include h

theorem after (n : ℕ) :
    (program a (n+2)).D = kept a ∧ (program a (n+2)).L = threshold a n ∧
      (program a (n+2)).byTwo = false := by
  cases n with
  | zero =>
    rw [h.threshold_zero]
    by_cases ha : a ≤ 1.72 <;> simp [program, third, second, ha]
  | succ n => exact ⟨rfl, rfl, rfl⟩

theorem later_basic (n : ℕ) : Basic (later a n) := by
  have hb := h.later_b n
  refine ⟨hb, h.pos.trans (h.le_threshold _), zero_le_one.trans h.D, ?_, ?_, min_le_right _ _⟩
  · exact le_min (by linarith only [h.range.1, h.D])
      (by change 1 ≤ (later a n).b + kept a/2; linarith only [hb, h.D])
  · exact (min_le_left _ _).trans h.e

theorem basic (n : ℕ) : Basic (program a n) := by
  match n with
  | 0 =>
    by_cases ha : a ≤ 1.72 <;> simp only [program, first, ha, ite_true, ite_false] <;>
      constructor <;> dsimp <;> linarith [h.pos, h.range.1, h.range.2]
  | 1 =>
    by_cases ha : a ≤ 1.72 <;> simp only [program, second, ha, ite_true, ite_false] <;>
      constructor <;> dsimp <;> linarith [h.pos, h.range.1, h.range.2, h.D]
  | 2 =>
    by_cases ha : a ≤ 1.72 <;> simp only [program, third, second, ha, ite_true, ite_false] <;>
      constructor <;> dsimp <;> linarith [h.pos, h.range.1, h.range.2, h.D, h.e]
  | n+3 => exact h.later_basic n

theorem next_le (n : ℕ) : (program a (n+1)).e ≤ (program a n).e := by
  match n with
  | 0 =>
    by_cases ha : a ≤ 1.72 <;> simp [program, first, second, ha]
    linarith [h.range.2]
  | 1 =>
    by_cases ha : a ≤ 1.72 <;> simp [program, second, third, kept, ha]
    linarith
  | 2 =>
    refine (min_le_left _ _).trans ?_
    change 4*a + kept a ≤ (third a).e
    by_cases ha : a ≤ 1.72 <;> simp [third, second, kept, ha]
    linarith
  | n+3 =>
    change (later a (n+1)).e ≤ (later a n).e
    unfold later
    dsimp only
    exact min_le_min le_rfl (by linarith only [threshold_mono a (n+1)])

theorem antitone : Antitone fun n => (program a n).e :=
  antitone_nat_of_succ_le h.next_le

theorem transfer (n : ℕ) : Transfer a n (program a n) (program a (n+1)) := by
  match n with
  | 0 =>
    by_cases ha : a ≤ 1.72
    · apply Transfer.lower
      · simp [program, first, ha]
      · simp only [program, first, initial, ite_eq_left ha]
        linarith [h.D]
      · simp only [program, first, second, kept, ite_eq_left ha]
        linarith
    · exact Transfer.detail rfl (le_of_not_ge ha) (by simp [program, first, ha])
        (by simp [program, first, ha]) (by simp [program, first, ha])
        (by simp [program, second, ha])
  | 1 =>
    by_cases ha : a ≤ 1.72
    · exact Transfer.keep (by simp [program, second, third, ha])
    · apply Transfer.lower
      · simp [program, second, ha]
      · simp only [program, second, ite_eq_right ha]
        linarith
      · simp only [program, second, third, kept, ite_eq_right ha]
        linarith
  | n+2 => exact Transfer.keep (le_of_eq ((h.after (n+1)).1.trans (h.after n).1.symm))

end Shape

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round
end
