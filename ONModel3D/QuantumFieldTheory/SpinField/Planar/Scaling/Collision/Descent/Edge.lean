module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Series.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Sharp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The short edge in isolation is the column at zero long and opposite
short sources. Its second coefficient attains the real-rooted bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open Stable Polynomial

variable {d : ℕ} {F : Data Bool}

theorem edge_column_coeff (F : Data Bool) {i : ℕ} (hi : i ≤ d) :
    (column d F 0 0).coeff i = entry F i 0 0 i / (i.factorial : ℝ)^2 := by
  rw [column_coeff d F 0 0 hi, Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr (Nat.zero_lt_succ _))]
  · simp [weight, sq]
  · intro n _ hn
    rw [zero_pow hn, mul_zero]

theorem Strip.edge_column (h : Strip d F) (hp : (column d F 0 0).Splits)
    (h1 : entry F 1 0 0 1 = 1)
    (h2 : entry F 2 0 0 2 = 2 * (1 - (d : ℝ)⁻¹)) :
    column d F 0 0 = base d ^ d := by
  have hd := h.pos
  have hk : (column d F 0 0).natDegree ≤ d := column_degree d F 0 0
  refine sharp hd hp hk ?_ ?_ ?_
  · rw [edge_column_coeff F (Nat.zero_le d)]
    simp [entry, row, h.vacuum]
  · rw [edge_column_coeff F hd, h1]
    simp
  · by_cases htwo : 2 ≤ d
    · rw [edge_column_coeff F htwo, h2]
      norm_num [Nat.factorial]
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (hk.trans_lt (lt_of_not_ge htwo))]
      have he : d = 1 := by omega
      simp [he]

theorem Strip.edge_coeff (h : Strip d F) (hp : (column d F 0 0).Splits)
    (h1 : entry F 1 0 0 1 = 1)
    (h2 : entry F 2 0 0 2 = 2 * (1 - (d : ℝ)⁻¹)) (i : ℕ) (hi : i ≤ d) :
    entry F i 0 0 i = (i.factorial : ℝ)^2 * (base d ^ d).coeff i := by
  rw [← h.edge_column hp h1 h2, edge_column_coeff F hi, mul_div_cancel₀]
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
