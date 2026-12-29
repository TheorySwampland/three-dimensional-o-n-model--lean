module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Advance.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Sector

/-! The two averages that vary with the aperture. The disk terms
in the endpoint do not depend on this angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change

open Set Real MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop

def transfer (S : Finset Sweep.Site → ℝ) (b R r : ℝ) :=
  2 * Radial.endpoint S b (log r) (log R)

def caps (S : Finset Sweep.Site → ℝ) (ρ : ProbabilityMeasure ℝ)
    (T : ℝ) (n : ℕ) (s w a : ℝ) :=
  dyadic (fun b => Probe.test ρ T n s (shoulders S b a)) w

def value (S : Finset Sweep.Site → ℝ) (ρ : ProbabilityMeasure ℝ)
    (T : ℝ) (n : ℕ) (s w : ℝ) :=
  dyadic (fun b => Probe.test ρ T n s (transfer S b)) w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change
end
