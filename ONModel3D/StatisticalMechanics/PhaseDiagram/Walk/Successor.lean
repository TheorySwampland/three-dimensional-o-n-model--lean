module

public import Mathlib.Data.Nat.Choose.Central

/-! Exact natural-number recurrences for the walk count in
ising-ii/random.md, lines 126–141. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

def term (n j : ℕ) := (n.choose j)^2 * (2*j).choose j

theorem central_succ (j : ℕ) :
    (2*(j+1)).choose (j+1) = (2*j).choose j * (2*(2*j+1)) / (j+1) := by
  rw [← Nat.centralBinom_eq_two_mul_choose, ← Nat.centralBinom_eq_two_mul_choose j,
    mul_comm (Nat.centralBinom j), ← Nat.succ_mul_centralBinom_succ,
    Nat.mul_div_cancel_left _ (Nat.succ_pos j)]

theorem term_succ (n j : ℕ) :
    term n (j+1) = term n j * (n-j)^2 * (2*(2*j+1)) / (j+1)^3 := by
  have he : (j+1)^3 * term n (j+1) = term n j * (n-j)^2 * (2*(2*j+1)) := by
    calc
      _ = (n.choose (j+1) * (j+1))^2 * ((j+1) * Nat.centralBinom (j+1)) := by
        rw [term, Nat.centralBinom_eq_two_mul_choose]
        ring
      _ = _ := by
        rw [Nat.choose_succ_right_eq, Nat.succ_mul_centralBinom_succ,
          Nat.centralBinom_eq_two_mul_choose, term]
        ring
  rw [← he, Nat.mul_div_cancel_left _ (pow_pos (Nat.succ_pos j) 3)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
