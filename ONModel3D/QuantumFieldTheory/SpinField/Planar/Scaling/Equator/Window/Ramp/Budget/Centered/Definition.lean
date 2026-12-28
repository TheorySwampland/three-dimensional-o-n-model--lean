module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Buffer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Layout

/-! Conditional information density with a pre-existing Gaussian panel.
The charged likelihood changes only the middle strip of the panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered

open MeasureTheory Finset White Buffer

def logDensity (ν : Channel.State) (X : ℝ) (U J : Finset Site)
    (D : Finset Tag) (p : Sample) : ℝ :=
  Real.log (White.density ν X U J D p)

def middle (ν : Channel.State) (X : ℝ) (U V W : Finset Site)
    (Y : Panel) (l : ℝ) (p : Sample) : ℝ :=
  logDensity ν X U (V ∪ W) (Bridge.tags Y) p -
    logDensity ν X U (V ∪ W) (Bridge.tags (part Y (side W Y.support l))) p

def increment (ν : Channel.State) (X : ℝ) (U J P W : Finset Site)
    (Y : Panel) (p : Sample) : ℝ :=
  let f := fun A => logDensity ν X U A (Bridge.tags Y) p
  f (J ∪ P ∪ W) + f J - f (J ∪ P) - f (J ∪ W)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered
end
