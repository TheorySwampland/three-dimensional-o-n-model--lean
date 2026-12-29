module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Definition

/-! # Local band costs with a square-root modulus

The budget is allowed to vary with the scale. The upper radius in a
step test is imposed before looking at either of the two tips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step Arm.Slot.Step.Jump

def StepCost (S : Finset Sweep.Site → ℝ) (C D L : ℝ) : Prop :=
  ∀ F : Frame, Test F → D ≤ F.R → F.R ≤ L → F.reading S ≤ C * √(F.e/F.R)

def Band (S : Finset Sweep.Site → ℝ) (C D : ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ E : Frame, 0 < E.R → 0 < E.e → E.e ≤ 5*E.R/2 → D ≤ E.R →
    E.flatReading S ≤ C * (1+v (8*E.R/5)) * √(E.e/E.R)

def History (S : Finset Sweep.Site → ℝ) (C D : ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ r > (0:ℝ), StepCost S (C*(1+v r)) D (r/2)

def Absorbed (S : Finset Sweep.Site → ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ δ > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ r > (0:ℝ), excess S r (8*r) ≤ K + δ*v r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap
end
