module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Round.Row

/-! Uniform bounds on all cutoffs of the common progression. The two
cross-term inequalities correspond to the two candidates for the
effective information exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round

open Set

variable {a : ℝ}

structure Shape (a : ℝ) : Prop where
  range : a ∈ Icc (1.6 : ℝ) 2
  D : 1 ≤ kept a
  pos : 0 ≤ initial a
  start : initial a ≤ target a
  finish : target a ≤ initial a + 0.09 * 16
  dist : target a - initial a ≤ a
  b : 1 ≤ 12.8 + kept a - 2*target a
  e : 4*a + kept a ≤ 10
  previous : 8.005 ≤ 5*a + kept a - 2*(target a - initial a) - 0.0004
  current : 8.005 ≤ a + 12.8 + 1.5*kept a - 2*target a - 0.18 - 0.0004

theorem shape (ha : a ∈ Icc (1.6 : ℝ) 2) : Shape a := by
  refine ⟨ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [target, initial, kept] <;> split_ifs <;> linarith [ha.1, ha.2]

namespace Shape

variable (h : Shape a)
include h

omit h in
theorem threshold_le (a : ℝ) (n : ℕ) : threshold a n ≤ target a := min_le_left _ _

theorem le_threshold (n : ℕ) : initial a ≤ threshold a n :=
  le_min h.start (le_add_of_nonneg_right (by positivity))

theorem threshold_zero : threshold a 0 = initial a := by simp [threshold, h.start]

theorem threshold_last : threshold a 16 = target a := by
  simpa only [threshold, Nat.cast_ofNat] using min_eq_left h.finish

omit h in
theorem threshold_mono (a : ℝ) (n : ℕ) : threshold a n ≤ threshold a (n+1) := by
  unfold threshold
  gcongr
  omega

omit h in
theorem threshold_step (a : ℝ) (n : ℕ) : threshold a (n+1) ≤ threshold a n + 0.09 := by
  unfold threshold
  rw [← min_add_add_right]
  apply min_le_min
  · linarith
  · push_cast
    linarith

theorem threshold_dist (n : ℕ) : target a - threshold a n ≤ a :=
  (sub_le_sub_left (h.le_threshold n) _).trans h.dist

theorem later_b (n : ℕ) : 1 ≤ (later a n).b := by
  change 1 ≤ 12.8 + kept a - 2*threshold a (n+1)
  linarith only [h.b, threshold_le a (n+1)]

theorem later_e (n : ℕ) :
    8.005 ≤ a + (later a n).e - 0.0004 - 2*(target a - threshold a n) := by
  unfold later
  dsimp only
  rw [le_sub_iff_add_le, le_sub_iff_add_le, ← sub_le_iff_le_add']
  refine le_min ?_ ?_
  · linarith only [h.previous, h.le_threshold n]
  · linarith only [h.current, threshold_step a n]

end Shape

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round
end
