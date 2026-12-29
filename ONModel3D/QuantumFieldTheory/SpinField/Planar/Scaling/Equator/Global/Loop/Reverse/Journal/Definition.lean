module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Variation

/-! Signed radial change at a fixed fractional distance from the disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse
open Probe.Straight

variable {S : Finset Sweep.Site → ℝ} {M q t L A δ C v : ℝ} {n k : ℕ}

def J (S : Finset Sweep.Site → ℝ) (n : ℕ) (t : ℝ) :=
  Edge.relative S n (exp t) (t + log (1 - turn n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
