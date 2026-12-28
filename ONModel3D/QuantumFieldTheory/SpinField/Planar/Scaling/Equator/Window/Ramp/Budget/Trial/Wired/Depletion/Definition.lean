module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Environment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Wire
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Price

/-! A one-charge replacement at the remote wired root. Depletion can
vary from site to site, including at the root. Both sides use exactly
the same depleted graph and the same finite box. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset Filter
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph response)
open NonGaussian.Bridge.Chain.Signed (environment)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot fixed)
open Thermal.Length.Weak (left sample)
open Thermal.Exclusion.Wall.Response.Vector (outside)
open Plan.Scale (State leg)

def RelativeArm (ν : State) (K : ℝ) : Prop :=
  ∀ s d : ℕ, 1 ≤ s → 4096*s ≤ d → ∀ᶠ N : ℕ in atTop,
    ∀ q : Option ↥(box N) → ℝ, 0 ≤ q → q ≤ 1 →
    (∀ i : ↥(box N), i.val ∈ box (4*s) → q (some i) = 1) →
    let g := environment (identify (freeGraph betaChi_pos.le (box N)) (oneRoot (outside d N))) q
    fixed g none ((left s N).image some) ≤ K / ((s:ℝ)^3 * leg ν s) *
      ∑ z ∈ box (3*s), response g 1 none (sample N z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired
