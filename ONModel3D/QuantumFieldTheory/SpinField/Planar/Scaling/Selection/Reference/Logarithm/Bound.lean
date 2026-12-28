module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Logarithm.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Estimate
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Linarith

/-! Single-deletion bounds keep every ratio in the disk of radius
one half around one. Consequently the whole complex pressure is
bounded by a constant times the sum of the local costs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Logarithm

open Finset Real
open scoped Classical

variable {I : Type*} {G : Gas I} {a : I → ℂ} {s : Finset I} {w : I → ℝ}
    (rank : I → ℕ) (h : G.Small a w s) {i : I}

private theorem twice (u : ℝ) (hu : 0 ≤ u) : 2*u ≤ exp u := by
  calc
    _ ≤ (u/2+1)^2 := by nlinarith only [sq_nonneg (u/2-1)]
    _ ≤ exp (u/2)^2 := pow_le_pow_left₀ (by linarith) (add_one_le_exp _) _
    _ = _ := by rw [sq, ← exp_add, add_halves]

include h

theorem increment (hi : i ∈ s) : ‖ratio G rank a s i - 1‖ ≤ w i / exp (w i) := by
  have ht : before rank s i ⊆ s := filter_subset _ _
  exact Gas.Small.relative (s := before rank s i) (by simp [before])
    (h.restrict (insert_subset hi ht))

theorem half (hi : i ∈ s) : ‖ratio G rank a s i - 1‖ ≤ 1 / 2 := by
  refine (increment rank h hi).trans ((div_le_div_iff₀ (exp_pos _) (by norm_num : (0:ℝ)<2)).mpr ?_)
  linarith only [twice _ (h.nonneg i hi)]

theorem slit (hi : i ∈ s) : ratio G rank a s i ∈ Complex.slitPlane := by
  have he := Complex.mem_slitPlane_of_norm_lt_one ((half rank h hi).trans_lt one_half_lt_one)
  rwa [add_sub_cancel] at he

theorem norm_summand (hi : i ∈ s) :
    ‖Complex.log (ratio G rank a s i)‖ ≤ 3/2 * w i := by
  have he := Complex.norm_log_one_add_half_le_self (half rank h hi)
  rw [add_sub_cancel] at he
  have hb := h.nonneg i hi
  exact he.trans (mul_le_mul_of_nonneg_left ((increment rank h hi).trans
    (div_le_self hb (one_le_exp_iff.mpr hb))) (by norm_num))

theorem bound : ‖value G rank a s‖ ≤ 3/2 * ∑ i ∈ s, w i := by
  rw [value, mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ hi => norm_summand rank h hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Logarithm
