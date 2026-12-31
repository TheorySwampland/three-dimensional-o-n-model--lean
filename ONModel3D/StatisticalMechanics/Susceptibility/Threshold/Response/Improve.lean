module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Lattice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A fixed finite set of marked bonds controls a local cosine, with
a constant uniform in the translate and the external test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response

open PhaseDiagram Synchronous
open QuantumFieldTheory.SpinField.NonGaussian.Bridge

def Improve (β : ℝ) (p : XY.Charge Site) (L : Finset LatticeBond) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ x : Site, ∀ X : Reading, IsTest X →
    cov (XY.freeState β) X (cosine (Arm.relabel (x + ·) p)) ≤
      C * (X (fun _ => XY.axis)) ^ δ * (raw X β (L.image (fun e => (x + e.1, e.2)))) ^ (1 - δ)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response
end
