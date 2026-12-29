module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Tip.Chart.Radius

/-! The angular discrepancy for the shoulder at each of the two contacts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Real Loop.Probe.Tip.Chart
open UniqueCFT.Entropy.Sweep.ArcLoop
open Loop.Probe

def bill (S : Finset Sweep.Site → ℝ) (j : End) (u b a κ r : ℝ) :=
  ∫ θ in Ioo (0:ℝ) a,
    |angular S (κ*r+r) r u (match j with | .inner => θ | .outer => π-θ) -
      (match j with | .inner => mixed S r (κ*r) b θ | .outer => same S r (κ*r+2*r) b θ)|

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
end
