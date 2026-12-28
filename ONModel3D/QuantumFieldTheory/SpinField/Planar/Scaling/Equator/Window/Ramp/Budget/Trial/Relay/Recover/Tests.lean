module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Long
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing.Definition

/-! The test-family version of the spatial variation estimate.
The shift acts on spins after resampling in the given parent box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Qualification (amplitude)
open Plan.Scale (State)
open Stress.Fixed (Observable)
open Smoothing.Spacing (Family)
open LayerBridge.Exterior (read)
open Distance (table)

variable {ν : State} {o u : Site} {A : ℝ} {r d b s : ℕ}

def response (o : Site) (d : ℕ) (X : Observable) (σ : SpinConfiguration 2) (x : Site) :=
  ∫ τ, X (shift (o + x) τ) ∂(updateLaw betaChi (move o (box d)) σ).toMeasure

/-- A uniform inequality for all finite families of continuous, centered,
sign-even tests. The family is chosen before taking the exterior average. -/
def Tests (ν : State) (b : ℕ) (A : ℝ) : Prop :=
  ∀ (o : Site) (r d s : ℕ), 1 ≤ r → 128 * r ≤ d → 64 * b * s ≤ d → ∀ u ∈ box s,
    ∀ {ι : Type} [Fintype ι] (X : ι → Observable), Family ν r X →
    (∫ σ, ∑ i, |((fwdDiff u)^[b] (response o d (X i) σ)) 0|
      ∂(Collar.localLaw o d).toMeasure) ≤
      A * (((r + b * s : ℕ) : ℝ) / d) ^ b * (amplitude ν d / amplitude ν r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover
end
