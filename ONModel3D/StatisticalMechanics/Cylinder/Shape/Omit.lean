module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Square
import Mathlib.Tactic

/-! The nonzero time frequencies admit a summable majorant even at zero transverse frequency and zero mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Real Filter Set
open scoped Topology

variable {s u v t : ℝ} {r : ℕ}

def omitted (s t : ℝ) (j : ℤ) := if j = 0 then 0 else pole s t j ^ 2

def timeMajorant (s : ℝ) (j : ℤ) := 4 * pole s ((2 * π / s)^2) j ^ 2

theorem omitted_nonneg (s t : ℝ) (j : ℤ) : 0 ≤ omitted s t j := by
  unfold omitted
  split
  · exact le_rfl
  exact sq_nonneg _

theorem time_summable (hs : 0 < s) : Summable (timeMajorant s) :=
  (summable_row hs (by positivity : 0 < (2 * π / s)^2)).mul_left 4

theorem omitted_le (hs : 0 < s) (ht : 0 < t) (j : ℤ) :
    omitted s t j ≤ timeMajorant s j := by
  rw [omitted, timeMajorant]
  split
  · positivity
  next hj =>
    have hm : 1 ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
    have hv : 1 ≤ (j:ℝ)^2 := by
      simpa only [one_pow, sq_abs] using pow_le_pow_left₀ zero_le_one hm 2
    have he : (2 * π / s)^2 ≤ (2 * π * j / s)^2 := by
      rw [mul_div_right_comm (2*π) (j:ℝ) s, mul_pow]
      exact le_mul_of_one_le_right (sq_nonneg _) hv
    have hq : pole s t j ≤ 2 * pole s ((2*π/s)^2) j := by
      rw [pole, pole, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [he, ht]
    simpa only [mul_pow, show (2:ℝ)^2 = 4 by norm_num] using
      pow_le_pow_left₀ (pole_pos s ht j).le hq 2

theorem row_split (hs : 0 < s) (ht : 0 < t) :
    row s t = 1 / t^2 + ∑' j, omitted s t j := by
  rw [row, (summable_row hs ht).tsum_eq_add_tsum_ite 0]
  have he : pole s t 0 ^ 2 = 1 / t^2 := by simp [pole]
  rw [he]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
