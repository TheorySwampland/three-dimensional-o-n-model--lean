module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Charge.Average
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Iteration.Result
import Mathlib.Tactic

/-! A fixed power of the small cube radius leaves enough layers for
the boundary cluster to die out near the observation window. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Charge

open Filter

variable {N : ℕ+} {β h : ℝ} {a j : Fin N}

theorem decay (hβ : 0 < β) (haj : a ≠ j) (hf : Cut.Free β a j h)
    (he : Cut.Exchange β a) (ht : Transfer.Reach β a j h) : Score.Decay β a j h := by
  filter_upwards [conditional hβ.le haj hf he ht,Iteration.bound hβ] with n hc hi w hw
  refine hi (Score.average β a (n^8) w) (Score.nonneg hβ.le a (n^8) w)
    (Score.monotone hβ.le a (n^8) w) (Score.bounded hβ.le a (n^8) w) ?_
  intro r hn hr
  exact increment hβ.le (Nat.sub_le r n) hr.le (by positivity) (hc w hw r hn hr)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Charge
