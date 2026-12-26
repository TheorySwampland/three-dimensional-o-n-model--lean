module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Round.Entry

/-! Check the error exponents of each payment, including all losses in
the effective information bound and the entrance threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round

namespace Shape

variable {a : ℝ} (h : Shape a)
include h

theorem mass (n : ℕ) : Mass a (program a n) := by
  match n with
  | 0 =>
    by_cases ha : a ≤ 1.72
    · apply Mass.split
      · simp [program, first, ha]
      · simp only [program, first, ite_eq_left ha, Q]
        linarith
      · simp only [program, first, initial, kept, ite_eq_left ha, Q]
        linarith
    · apply Mass.harmonic
      · simp [program, first, ha]
      · simp only [program, first, ite_eq_right ha, Q]
        linarith [h.range.2]
      · simp only [program, first, ite_eq_right ha, Q]
        linarith
      · simp only [program, first, ite_eq_right ha, Q]
        linarith [h.range.2]
  | 1 =>
    apply Mass.regular
    · by_cases ha : a ≤ 1.72 <;> simp [program, second, ha]
    · by_cases ha : a ≤ 1.72 <;>
        simp only [program, second, initial, ha, ite_true, ite_false, Q] <;> linarith
  | 2 =>
    apply Mass.regular
    · exact (h.after 0).2.2
    · by_cases ha : a ≤ 1.72 <;>
        simp only [program, third, second, initial, ha, ite_true, ite_false, Q] <;> linarith
  | n+3 =>
    apply Mass.regular rfl
    change 8.005 ≤ Q - (12.8 + kept a - 2*threshold a (n+1)) + kept a - 2*threshold a (n+1)
    unfold Q
    linarith

theorem mixed (n : ℕ) : Mixed a n (program a n) := by
  match n with
  | 0 =>
    apply Mixed.normal <;> by_cases ha : a ≤ 1.72 <;>
      simp only [program, first, ha, ite_true, ite_false] <;> linarith [h.range.1]
  | 1 =>
    apply Mixed.normal <;> by_cases ha : a ≤ 1.72 <;>
      simp only [program, second, ha, ite_true, ite_false] <;> linarith [h.range.1]
  | 2 =>
    apply Mixed.normal <;> by_cases ha : a ≤ 1.72 <;>
      simp only [program, third, second, kept, ha, ite_true, ite_false] <;> linarith [h.range.1]
  | n+3 =>
    obtain ⟨hD, hL, hX⟩ := h.after n
    refine Mixed.tower (n+2) (target a - threshold a n) rfl hX
      (h.threshold_dist n) ?_ (h.later_e n)
    rw [hD, hL, target]
    linarith

theorem terminal :
    (program a 18).byTwo = false ∧ 8.005 ≤ a + (program a 18).D + (program a 18).L := by
  obtain ⟨hD, hL, hX⟩ := h.after 16
  refine ⟨hX, ?_⟩
  change 8.005 ≤ a + (program a (16+2)).D + (program a (16+2)).L
  rw [hD, hL, h.threshold_last, target]
  linarith

end Shape

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round
end
