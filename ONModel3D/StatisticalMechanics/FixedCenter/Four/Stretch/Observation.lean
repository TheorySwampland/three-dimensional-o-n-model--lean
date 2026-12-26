module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Observation
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Range
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Count.Snapshot

/-! The block count tail is a nonnegative measurable function of the new observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stretch

open MeasureTheory Four.Stream
open Leaf (Side)
open Spot (level value ends atSide)

variable {N : ℕ+} {V E : Type} (G : Graph N V E)
  {C δ s : ℝ} {x x' : Snapshot N V E} {j : Spot.Site V E} {i : Side E}
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem measurable_tail (u : E → ℝ) (s B : ℝ) (j : Spot.Site V E) :
    Measurable (Spot.tail G u s B j) :=
  Count.measurable_block G u s B (ends G j)

theorem nonneg_tail (u : E → ℝ) (hs : 0 < s) (B : ℝ) (j : Spot.Site V E) (x : Snapshot N V E) :
    0 ≤ Spot.tail G u s B j x :=
  Count.nonneg_block G u hs B x (ends G j)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stretch
end
