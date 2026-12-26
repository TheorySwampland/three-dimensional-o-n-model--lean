module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Marking an arrow of either orientation gives the two adjacent-order
identities. The resulting recurrence will also control slopes without a
choice of angle integral representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel

variable {d : ℝ}

/-- The unnormalized first moment of the total number of arrows. -/
def H (d : ℝ) (j : ℕ) : ℝ := j * I d j + d * I d (j + 1)

@[simp] theorem H_zero (j : ℕ) : H 0 j = 0 := by
  cases j <;> simp [H]

theorem H_eq (hd : 0 < d) (j : ℕ) : H d j = I d j * psi d j := by
  rw [H, psi, mul_add, mul_comm (I d j), mul_div_cancel₀ _ (I_pos hd j).ne']

theorem mark_reverse (d : ℝ) (j n : ℕ) :
    term d j (n + 1) * ((n + 1 : ℕ) : ℝ) = d / 2 * term d (j + 1) n := by
  rw [term, term, show j + (n + 1) = j + 1 + n by omega, Nat.factorial_succ n, Nat.cast_mul,
    pow_succ (d / 2) n]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem mark_forward (d : ℝ) (j n : ℕ) :
    term d (j + 1) n * ((j + 1 + n : ℕ) : ℝ) = d / 2 * term d j n := by
  rw [term, term, show j + 1 + n = j + n + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
    pow_succ]
  have hn : ((j + n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem hasSum_pairs (d : ℝ) (j : ℕ) :
    HasSum (fun n => term d j n * (n : ℝ)) (d / 2 * I d (j + 1)) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  exact ((hasSum_I d (j + 1)).mul_left _).congr_fun (mark_reverse d j)

theorem hasSum_H (d : ℝ) (j : ℕ) :
    HasSum (fun n => term d j n * ((j : ℝ) + 2 * n)) (H d j) := by
  have h := ((hasSum_I d j).mul_left (j : ℝ)).add ((hasSum_pairs d j).mul_left 2)
  rw [show H d j = (j : ℝ) * I d j + 2 * (d / 2 * I d (j + 1)) by rw [H]; ring]
  exact h.congr_fun fun _ => by ring

theorem hasSum_psi (hd : 0 < d) (j : ℕ) :
    HasSum (fun n => term d j n * ((j : ℝ) + 2 * n)) (I d j * psi d j) := by
  rw [← H_eq hd]
  exact hasSum_H d j

theorem recurrence (d : ℝ) (j : ℕ) :
    d * I d j = 2 * ((j + 1 : ℕ) : ℝ) * I d (j + 1) + d * I d (j + 2) := by
  have h := ((hasSum_I d (j + 1)).mul_right ((j + 1 : ℕ) : ℝ)).add (hasSum_pairs d (j + 1))
  have he := h.unique (((hasSum_I d j).mul_left (d / 2)).congr_fun fun n => by
    rw [← mark_forward d j n, Nat.cast_add (j + 1) n, mul_add])
  linarith only [he]

theorem H_succ (d : ℝ) (j : ℕ) :
    H d (j + 1) = d * I d j - ((j + 1 : ℕ) : ℝ) * I d (j + 1) := by
  rw [H, recurrence d j]
  ring

theorem psi_recurrence (hd : 0 < d) (j : ℕ) :
    (psi d j - j) * (psi d (j + 1) + ((j + 1 : ℕ) : ℝ)) = d ^ 2 := by
  have h1 : (psi d j - j) * I d j = d * I d (j + 1) := by
    rw [sub_mul, mul_comm (psi d j), ← H_eq hd, H]
    ring
  have h2 : (psi d (j + 1) + ((j + 1 : ℕ) : ℝ)) * I d (j + 1) = d * I d j := by
    rw [add_mul, mul_comm (psi d _), ← H_eq hd, H_succ]
    ring
  apply mul_right_cancel₀ (I_pos hd j).ne'
  rw [mul_right_comm, h1, mul_assoc, mul_comm (I d (j + 1)), h2, sq, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel
end
