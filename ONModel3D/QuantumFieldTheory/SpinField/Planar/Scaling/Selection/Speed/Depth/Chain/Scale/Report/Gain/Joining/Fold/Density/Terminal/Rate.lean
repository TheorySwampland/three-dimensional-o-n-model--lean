module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Terminal.Packet
import Mathlib.Tactic.Ring

/-! Choose each of the three growth rates equal to one quarter of the available temporal decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Terminal

open Reference
open Real (exp)

theorem rate (C B V c : ℝ) (H n z t a d : ℕ) :
    C*(1+H)^a*exp (c/4*t) * (B*(1+n)^d*1*exp (c/4*t-c*t)) *
      ((1+(box z).card)*(V*exp (c/4*t))) =
    C*B*V*(1+H)^a*(1+n)^d*(1+(box z).card)*exp (-(c/4*t)) := by
  rw [show -(c/4*(t:ℝ)) = c/4*t + (c/4*t-c*t) + c/4*t by ring,
    Real.exp_add, Real.exp_add (_/4*_)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Terminal
end
