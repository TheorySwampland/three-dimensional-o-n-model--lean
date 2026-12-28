module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Shrink
import Mathlib.Tactic

/-! Cost of moving a pair of endpoints after shrinking the visited sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

def fraction (n : ℕ) := Real.exp (-(n : ℝ)⁻¹ / 2)

def gain (β : ℝ) (n : ℕ) := min 1 ((1 - fraction n) * β * fraction n ^ 2)

def toll (β B : ℝ) (n : ℕ) := B + 9 - 2 * Real.log (gain β n)

variable {β B : ℝ} {n : ℕ}

theorem fraction_pos (n : ℕ) : 0 < fraction n := Real.exp_pos _

theorem fraction_lt (hn : 0 < n) : fraction n < 1 :=
  Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) two_pos)

theorem gain_pos (hβ : 0 < β) (hn : 0 < n) : 0 < gain β n :=
  lt_min one_pos (mul_pos (mul_pos (sub_pos.mpr (fraction_lt hn)) hβ) (sq_pos_of_pos (fraction_pos n)))

theorem gain_le (β : ℝ) (n : ℕ) : gain β n ≤ 1 := min_le_left _ _

theorem toll_pos (hβ : 0 < β) (hB : 0 < B) (hn : 0 < n) : 0 < toll β B n := by
  have hl := Real.log_nonpos (gain_pos hβ hn).le (gain_le β n)
  rw [toll]
  linarith

theorem reduction (hβ : 0 < β) (hB : 0 < B) (hn : 0 < n) (l : ℕ) (t : ℝ) :
    Real.exp (-(toll β B n * (l + 1) + t / n)) * Real.exp ((B * l + 9 + t) / n) ≤
      gain β n ^ l * gain β n ^ l := by
  have hg := gain_pos hβ hn
  have hl := Real.log_nonpos hg.le (gain_le β n)
  have huv : (B * l + 9) / n ≤ B * l + 9 := by
    exact div_le_self (by positivity) (by exact_mod_cast hn)
  rw [← Real.exp_add, ← Real.exp_log hg, ← Real.exp_natCast_mul, ← Real.exp_add,
    Real.exp_le_exp, add_div (B * l + 9), toll]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
