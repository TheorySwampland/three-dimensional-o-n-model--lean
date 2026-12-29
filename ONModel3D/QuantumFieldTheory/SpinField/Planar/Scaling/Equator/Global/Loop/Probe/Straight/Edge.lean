module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.UpperLog
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Lower

/-! The rounded polygon estimate with a short arm allowance.
Its additive term survives both radial paths without any factor
depending on the number of sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M D : ℝ}

theorem bound (hs : StripEntropy S M) (hf : FlipInvariant S) (he : ExteriorDecay S)
    (hD : ∀ t, Tube.reading S t ∈ Icc 0 D) (hsl : Leakage.SlopeBudget S)
    (hsolo : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ β ∈ Ioc (0:ℝ) (1/2000000), ∀ t : ℝ,
      (∫ s in Potential.band k, Side.debit S β (t+s)) ≤ C) :
    Leakage.Transfer S :=
  transfer hs hD (upper hs hf he hD hsolo) (lower hs hf (fun t => (hD t).1) hsl)

theorem bound_log (hs : StripEntropy S M) (hf : FlipInvariant S) (he : ExteriorDecay S)
    (hD : ∀ t, Tube.reading S t ∈ Icc 0 D) (hsl : Leakage.SlopeBudget S)
    (hsolo : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ β ∈ Ioc (0:ℝ) (1/2000000), ∀ t : ℝ,
      (∫ s in Potential.band k, Side.debit S β (t+s)) ≤ C * (1+|log β|)) :
    Leakage.Transfer S :=
  transfer hs hD (upper_log hs hf he hD hsolo) (lower hs hf (fun t => (hD t).1) hsl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge
end
