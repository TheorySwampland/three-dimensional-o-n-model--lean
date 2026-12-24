module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Pairs
import Mathlib.Tactic.LinearCombination

/-! The two pairings of an even number of planes anticommute and have the same
square. Two planes in four coordinates are already enough,
continuity/smooth-charge.md, lines 83–92. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open LeeYang PhaseDiagram

variable {N : ℕ+} {r : ℕ}

theorem pairs_cross_swap (hr : 2 ∣ r) (hN : 2 * r ≤ N.val) (c : Fin N) :
    (pairs r hN).swap ((cross hr hN).swap c) = (cross hr hN).swap ((pairs r hN).swap c) := by
  by_cases h : c.val < 2 * r
  · have hc : c.val % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have h1 : ((cross hr hN).swap c).val < 2 * r := by
      rw [cross_val hr hN h]
      split_ifs <;> omega
    have h2 : ((pairs r hN).swap c).val < 2 * r := by
      rw [pairs_val hN h]
      split_ifs <;> omega
    ext
    rw [pairs_val hN h1, cross_val hr hN h2, cross_val hr hN h, pairs_val hN h]
    split_ifs <;> omega
  · have h1 : (cross hr hN).swap c = c := dite_eq_right h
    have h2 : (pairs r hN).swap c = c := dite_eq_right h
    rw [h1, h2, h1]

theorem pairs_cross_sign (hr : 2 ∣ r) (hN : 2 * r ≤ N.val) (c : Fin N) :
    (cross hr hN).sign c * (pairs r hN).sign ((cross hr hN).swap c) =
      -((pairs r hN).sign c * (cross hr hN).sign ((pairs r hN).swap c)) := by
  by_cases h : c.val < 2 * r
  · have h1 : (cross hr hN).swap c = ⟨if c.val % 4 < 2 then c.val + 2 else c.val - 2,
        by split_ifs <;> omega⟩ := dite_eq_left h
    have h2 : (pairs r hN).swap c = ⟨if c.val % 2 = 0 then c.val + 1 else c.val - 1,
        by split_ifs <;> omega⟩ := dite_eq_left h
    rw [h1, h2]
    change (if c.val < 2 * r then _ else _ : ℝ) *
      (if (if c.val % 4 < 2 then c.val + 2 else c.val - 2) < 2 * r then
        if (if c.val % 4 < 2 then c.val + 2 else c.val - 2) % 2 = 0 then -1 else 1 else 0) =
      -((if c.val < 2 * r then _ else _) *
        (if (if c.val % 2 = 0 then c.val + 1 else c.val - 1) < 2 * r then
          if (if c.val % 2 = 0 then c.val + 1 else c.val - 1) % 4 = 0 ∨
            (if c.val % 2 = 0 then c.val + 1 else c.val - 1) % 4 = 3 then -1 else 1 else 0))
    rw [ite_eq_left h, ite_eq_left h]
    have hc : c.val % 4 = 0 ∨ c.val % 4 = 1 ∨ c.val % 4 = 2 ∨ c.val % 4 = 3 := by omega
    rcases hc with e | e | e | e
    all_goals
      split_ifs <;> first | omega | norm_num
  · have h1 : (cross hr hN).sign c = 0 := ite_eq_right h
    have h2 : (pairs r hN).sign c = 0 := ite_eq_right h
    rw [h1, h2, zero_mul, zero_mul, neg_zero]

theorem pairs_sign_sq (hr : 2 ∣ r) (hN : 2 * r ≤ N.val) (c : Fin N) :
    (cross hr hN).sign c * (cross hr hN).sign c = (pairs r hN).sign c * (pairs r hN).sign c := by
  change (if c.val < 2 * r then if c.val % 4 = 0 ∨ c.val % 4 = 3 then (-1:ℝ) else 1 else 0) *
    (if c.val < 2 * r then if c.val % 4 = 0 ∨ c.val % 4 = 3 then -1 else 1 else 0) =
    (if c.val < 2 * r then if c.val % 2 = 0 then -1 else 1 else 0) *
      (if c.val < 2 * r then if c.val % 2 = 0 then -1 else 1 else 0)
  split_ifs <;> norm_num

/-- The pair of complex structures on the first `2 * r` coordinates. -/
def quaternionPair (hr : 2 ∣ r) (hN : 2 * r ≤ N.val) : Pair N where
  first := (pairs r hN).turn
  second := (cross hr hN).turn
  square x := by
    ext c
    rw [Pairing.turn_op, Pairing.turn_op, Pairing.turn_op, Pairing.turn_op, Pairing.odd,
      Pairing.odd, Pairing.involutive, Pairing.involutive]
    linear_combination (-(x c)) * pairs_sign_sq hr hN c
  anti x := by
    ext c
    change (cross hr hN).turn.op ((pairs r hN).turn.op x) c =
      -((pairs r hN).turn.op ((cross hr hN).turn.op x) c)
    rw [Pairing.turn_op, Pairing.turn_op, Pairing.turn_op, Pairing.turn_op, pairs_cross_swap hr hN]
    linear_combination (x ((cross hr hN).swap ((pairs r hN).swap c))) * pairs_cross_sign hr hN c

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
