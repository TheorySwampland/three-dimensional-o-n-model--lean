module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Tip.Chart.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Front.Time

/-! Both moving circular histories in coordinates based at the tangency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real Loop.Probe.Tip.Chart

def trail (j : End) (R r u : ℝ) : Set ℂ :=
  {z | ∃ v ∈ Icc 0 u,
    (z.re - (R+r)*sin v)^2 + (z.im - (match j with
      | .inner => R - (R+r)*cos v
      | .outer => (R+r)*cos v - (R+2*r)))^2 < r^2}

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
end
