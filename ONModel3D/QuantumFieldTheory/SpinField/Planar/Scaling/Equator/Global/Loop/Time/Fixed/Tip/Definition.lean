module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Join
public import UniqueCFT.Entropy.SweepRoot
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Both tip costs use the same disk root and angular parameter.
The single shoulder is continued along the tangent at the junction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

open UniqueCFT.Entropy.Sweep.Shoulder (left rise point)

def clip (S : Finset Sweep.Site → ℝ) (r a : ℝ) (f : ℝ → ℝ) :=
  r^2 * ∫ θ in (0:ℝ)..a, sin θ * (rootMean S r - f θ)

def inner (S : Finset Sweep.Site → ℝ) (r R b a : ℝ) :=
  clip S r a (Quiet.Chord.mixed S r R b)

def outer (S : Finset Sweep.Site → ℝ) (r X b a : ℝ) :=
  clip S r a (Quiet.Chord.same S r X b)

def single (S : Finset Sweep.Site → ℝ) (r b a : ℝ) :=
  clip S r a (fun θ => TwoSided.pressure S (left r b) (-point r b (rise r θ)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
