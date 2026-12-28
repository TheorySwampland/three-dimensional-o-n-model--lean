module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Basic

/-! A point at a first entrance into the eightfold cube. Both the
stationary source and the lower comparison row keep the radii of
the two prefixes already read, including the exterior contraction. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port


open StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph response)
open NonGaussian.Bridge.Chain.Signed (environment)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot fixed)
open Thermal.Length.Weak (left sample)
open Thermal.Exclusion.Wall.Response.Vector (outside)
open Plan.Scale (State leg)

open Pair (graph)
open Current.Twist.Row.Jump (mean)
open Filter

def Bound (ν : State) (K : ℝ) : Prop :=
  ∀ s d : ℕ, 1 ≤ s → 4096*s ≤ d → ∀ᶠ N : ℕ in atTop,
    ∀ q : Option ↥(box N) → ℝ, 0 ≤ q → q ≤ 1 →
    (∀ i ∈ Pair.inner (8*s) N, q i = 1) → ∀ u ∈ Pair.inner (8*s) N,
    (∃ z, z ∉ Pair.inner (8*s) N ∧ (graph d N).jump z u ≠ 0) →
      fixed (environment (graph d N) q) u (Pair.inner s N) ≤
        K / leg ν s * mean (graph d N) q (sample N) (box (3*s)) u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port
