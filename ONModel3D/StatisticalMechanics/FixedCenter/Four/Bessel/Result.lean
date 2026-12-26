module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel.Tilt
import Mathlib.Tactic.Ring

/-! The second moment at fixed net current. Mark one arrow of each
orientation to obtain the part of the square beyond the squared current. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel

theorem hasSum_opposite (d : ℝ) (j : ℕ) :
    HasSum (fun n => term d j n * n * ((j : ℝ) + n)) ((d / 2) ^ 2 * I d j) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
  refine ((hasSum_I d j).mul_left _).congr_fun fun n => ?_
  have h : (j : ℝ) + ((n + 1 : ℕ) : ℝ) = ((j + 1 + n : ℕ) : ℝ) := by push_cast; ring
  rw [mark_reverse, h, mul_assoc, mark_forward, sq, mul_assoc]

theorem hasSum_sq (d : ℝ) (j : ℕ) :
    HasSum (fun n => term d j n * ((j : ℝ) + 2 * n) ^ 2)
      (I d j * ((j : ℝ) ^ 2 + d ^ 2)) := by
  have h := ((hasSum_I d j).mul_right ((j : ℝ) ^ 2)).add ((hasSum_opposite d j).mul_left 4)
  rw [show I d j * ((j : ℝ) ^ 2 + d ^ 2) =
    I d j * j ^ 2 + 4 * ((d / 2) ^ 2 * I d j) by ring]
  exact h.congr_fun fun n => by ring

variable {d : ℝ}

/-- The conditional variance in the Bessel law. -/
theorem hasSum_variance (hd : 0 < d) (j : ℕ) :
    HasSum (fun n => term d j n * (((j : ℝ) + 2 * n) - psi d j) ^ 2)
      (I d j * ((j : ℝ) ^ 2 + d ^ 2 - psi d j ^ 2)) := by
  have h := ((hasSum_sq d j).sub ((hasSum_psi hd j).mul_right (2 * psi d j))).add
    ((hasSum_I d j).mul_right (psi d j ^ 2))
  rw [show I d j * ((j : ℝ) ^ 2 + d ^ 2 - psi d j ^ 2) =
    I d j * ((j : ℝ) ^ 2 + d ^ 2) - I d j * psi d j * (2 * psi d j) +
      I d j * psi d j ^ 2 by ring]
  exact h.congr_fun fun n => by ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel
end
