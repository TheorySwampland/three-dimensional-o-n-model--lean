module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance.Weight

/-! Weighted derivative increments for the actual spatially symmetric
representative. No loss is incurred by changing the reference point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit

open Finset Atlas Pressure.Geometry
open Spherical.Projection
open Spherical.Projection.Carrier
open scoped Classical
open Network.Flow
open Spherical.Projection.Registration (Model)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}

set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 120000

local notation "W₀" => Carrier.Common E
local notation "σ" => (1/((n*b:ℕ):ℝ))
local notation "ρ" => (1/(n:ℝ))
variable [CompleteSpace E] (s : Step M E U n b ha k c D B p δ R Z H L C)
local notation "R₁" => (Canvas.Reversal.isometry (spatial (n*b) ha E))
local notation "R₀" => (Canvas.Reversal.isometry (spatial n ha E))
local notation "D₀" => Balance.mean (R₁) (Balance.push (R₁) (R₀)) s.combine.derivative

omit [CompleteSpace E] in
private theorem reverse_weight (τ r : ℝ) (x : Atlas.Space) (y : Body n ha (W₀)) :
    Terms.weight n ha (W₀) τ r (Atlas.flip x) ((R₀) y) =
      (R₀) (Terms.weight n ha (W₀) τ r x y) := by
  rw [spatial_weight,Atlas.flip_twice]

namespace Step

attribute [local irreducible] Geometry.source Cost.Stage.dispatch Terms.paired

theorem weighted {r τ : ℝ} (ht : 0 ≤ τ) (hs : τ*A ≤ 1/8) (hr : 0 < r)
    (hn : 1 ≤ r*n) (z : Atlas.Space) {v : Body (n*b) ha (W₀)} (hv : ‖v‖ ≤ R)
    (u : Body (n*b) ha (W₀)) :
    ‖Terms.weight n ha (W₀) τ r z (((D₀) v - (D₀) 0) u)‖ ≤
      Distance.price R (2*(2*Z)) * ‖v‖ * ‖Terms.weight (n*b) ha (W₀) τ r z u‖ := by
  have he (x : Atlas.Space) (y : Body (n*b) ha (W₀)) (hy : ‖y‖ ≤ R)
      (t : Body (n*b) ha (W₀)) :
      ‖Terms.weight n ha (W₀) τ r x
        ((s.combine.derivative y - s.combine.derivative 0) t)‖ ≤
        Distance.price R (2*(2*Z)) * ‖y‖ * ‖Terms.weight (n*b) ha (W₀) τ r x t‖ :=
    s.q.paired_spatial s.x s.y s.a s.m s.he ht hs hr hn x hy t
  exact Balance.weighted (C := Distance.price R (2*(2*Z))) (R := R)
    (R₁) (R₀) s.combine.derivative Atlas.flip
    (Terms.weight (n*b) ha (W₀) τ r) (Terms.weight n ha (W₀) τ r)
    (reverse_weight τ r) (spatial_weight τ r) he z hv u

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit
end
