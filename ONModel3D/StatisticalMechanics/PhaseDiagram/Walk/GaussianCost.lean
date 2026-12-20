module

public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Numerical bound for the product of three Gaussian integrals,
ising-ii/random.md, lines 143–148. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

theorem gaussian_cost {n : ℕ} (hn : 0 < n) :
    2 * (Real.sqrt (Real.pi / (47/144 * (n:ℝ))) / (2*Real.pi))^3 ≤
      (0.242:ℝ) / ((n:ℝ)*Real.sqrt n) := by
  have hπ := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d2.le 3
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← pow_mul, Nat.mul_comm 3 2, pow_mul, div_pow, Real.sq_sqrt (by positivity),
    div_pow (0.242 : ℝ), mul_pow (n : ℝ), Real.sq_sqrt hp.le]
  field_simp
  linarith only [hπ]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
