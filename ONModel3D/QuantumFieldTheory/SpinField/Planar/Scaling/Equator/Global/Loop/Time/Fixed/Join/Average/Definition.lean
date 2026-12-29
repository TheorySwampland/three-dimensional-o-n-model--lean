module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Tip.Definition
public import UniqueCFT.Entropy.Loop.Rate

/-! The outer shoulder error after subtracting the radial contribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Join

open MeasureTheory Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

def outerError (S : Finset Sweep.Site → ℝ) (r X b a : ℝ) :=
  outer S r X b a + single S r b a - (straightLog S (log r) - pairLog S (log r)) +
    r/(2*(X-r)) * (∫ t in log r..log X, straightLog S t - pairLog S t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Join
end
