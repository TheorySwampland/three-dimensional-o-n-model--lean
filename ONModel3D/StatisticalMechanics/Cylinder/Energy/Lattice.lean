module

public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Bound
import ONModel3D.StatisticalMechanics.ExternalField.Limit.Sum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The exponential majorant for one mode is summable on the
punctured square lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy

open Real

theorem summable_modes {c : ℝ} (hc : 0 < c) :
    Summable fun k : Mode => Real.exp (-(c * length k)) := by
  have hs := ExternalField.Limit.summable_exp_abs (half_pos hc)
  have hp := hs.mul_of_nonneg hs (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  let coord (k : Mode) := (k.val 0, k.val 1)
  have hi : Function.Injective coord := by
    intro k l h
    refine Subtype.ext ?_
    funext i
    fin_cases i
    · exact congrArg Prod.fst h
    exact congrArg Prod.snd h
  refine (hp.comp_injective hi).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_
  intro k
  simp only [Function.comp_apply, coord, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left (abs_coord_le k 0) hc.le,
    mul_le_mul_of_nonneg_left (abs_coord_le k 1) hc.le]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy
end
