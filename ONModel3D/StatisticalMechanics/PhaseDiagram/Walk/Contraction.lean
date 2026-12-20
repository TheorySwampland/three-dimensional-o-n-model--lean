module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The strict contraction in ising-ii/random.md, lines 3–7 and 148,
using the rational upper bound for the Green function. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

theorem contraction {n β : ℝ} (hn : 2 ≤ n) (hb : β ≤ 0.2529*n) :
    5 * β * Real.sqrt (n+8) / (n*(n+2)) < 1 := by
  have hn' : 0 < n := lt_of_lt_of_le zero_lt_two hn
  have hs : 5 * 0.2529 * Real.sqrt (n+8) < n+2 := by
    rw [← sq_lt_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [hn, sq_nonneg (n-2)]
  rw [div_lt_iff₀ (by positivity), one_mul]
  calc
    _ ≤ 5 * (0.2529*n) * Real.sqrt (n+8) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity))
        (Real.sqrt_nonneg _)
    _ = n * (5 * 0.2529 * Real.sqrt (n+8)) := by ring
    _ < _ := mul_lt_mul_of_pos_left hs hn'

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
