module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Fee.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Fee.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use one set of constants for all positions in each logarithmic window. The exponent for the moment of the whole word is chosen before the depth multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Fee

open Real WordJet PowerSeries
open Density.Still (charge)

variable {n j k M A : ℕ} {J K W ε X D t : ℝ}

structure Scale (j n M A : ℕ) (J K X W ε : ℝ) : Prop where
  clipped : 1 ≤ J
  word : 1 ≤ K
  length : 1 ≤ X
  large : 2 ≤ j
  positive : 1 ≤ W
  upper : W ≤ j
  small : ε*j ≤ W
  count : ((n+1:ℕ):ℝ) ≤ X*W
  accuracy : (M:ℝ)+total J K X+1 ≤ A

variable (s : Scale j n M A J K X W ε)

include s

theorem Scale.unit (k : ℕ) : testNorm k 1 1 ≤ exp (weight K X*W) := by
  rw [test_one]
  exact one_le_exp_iff.mpr (mul_nonneg (weight_nonneg s.word s.length)
    (zero_le_one.trans s.positive))

theorem Scale.payment {b g : ℝ} (hb : 0 ≤ b) (hg : 0 ≤ g)
    {u v x y : Direction} (hu : testNorm k 1 u ≤ exp (weight K X*W))
    (hv : testNorm k 1 (v-x) ≤ exp (-(A:ℝ)*j))
    (hx : testNorm k 1 (x-y) ≤ exp (-(A:ℝ)*j))
    (hy : testNorm k 1 y ≤ exp (4*ε*j)*charge J (6*ε) j n*b*g + exp (-(A:ℝ)*j)) :
    testNorm k 1 (u*v) ≤ exp (total J K X*W)*b*g + exp (-(M:ℝ)*j) :=
  pay s.clipped s.word s.length s.large s.upper s.small s.count s.accuracy hb hg hu hv hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Fee
end
