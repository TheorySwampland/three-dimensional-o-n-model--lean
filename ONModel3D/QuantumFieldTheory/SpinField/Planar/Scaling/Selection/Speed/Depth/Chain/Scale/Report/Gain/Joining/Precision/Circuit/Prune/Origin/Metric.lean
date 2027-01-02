module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines
import Mathlib.Tactic.Ring

/-! Control the chart distance and footprint of a slot after a common translation and dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin

open Finset Network Network.Flow Spherical
open Letter.Period.Magnetic
open Spherical.Mixed (Graph)
open Shield.Frontier.Letter.Activation.Route.Trace.Chart (unit_lower)
open QFTInfra.Foundation (Point)
open scoped Classical

theorem chart_le (pole : Atlas.Space) (x y : Point 2) :
    dist (Atlas.chart pole x) (Atlas.chart pole y) ≤ 2 * ‖x-y‖ := by
  rw [Atlas.chart_dist]
  refine le_trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) ?_) (Current.Multiple.radius_le_norm _)
  have h := Real.sqrt_le_sqrt (mul_le_mul (Atlas.unit_le x) (Atlas.unit_le y)
    (Atlas.unit_pos _).le zero_le_one)
  rwa [one_mul,Real.sqrt_one] at h

variable (pole : Atlas.Space) (hz : ‖pole‖ = 1) (v : Sphere) (w : Flow.Family) {s : ℝ}

local notation "Y₀" => Graph.single pole hz (Placement.place (Prod.fst v) (Prod.snd v) w)

theorem placed_gap (hb : ∀ j, QFTInfra.Foundation.radius ((Y₀).word.2 j).center ≤ 2)
    (hs : 0 ≤ s) (hu : s ≤ 1/8) (hf : 16*s ≤ v.2.val) :
    (Y₀).gap s ≤ 32^3 * gaps w.2 2 := by
  let p := fun j => (w.2 j).center
  let q := fun j => (w.2 j).first
  let ρ := v.2
  let b := v.1
  have hc (j) : ((Y₀).word.2 j).center = ρ.val • p j + b :=
    Initial.Place.center v (w.2 j)
  have he (j) : 1/8 ≤ Atlas.unit (ρ.val • p j + b) := by
    exact (by norm_num : (1:ℝ)/8 ≤ 1/2).trans
      ((unit_lower (hb j)).trans_eq (congrArg Atlas.unit (hc j)))
  have hp : (Y₀).point = Atlas.chart pole ∘ fun j => ρ.val • p j + b := by
    funext j
    exact congrArg (Atlas.chart pole) (hc j)
  have hq : (Y₀).initialScale = (fun j => Atlas.unit (ρ.val • p j + b) * (ρ.val * q j)) := by
    funext j
    change Atlas.unit ((Y₀).word.2 j).center *
      (Placement.shift b (Item.scale ρ (w.2 j))).first = _
    rw [hc,Placement.first_shift,Item.first_scale]
  rw [Graph.gap,hp,hq]
  exact Spherical.Projection.Footprint.scaled (p := p) (a := q) hz b he
    (fun j => (w.2 j).first_pos) hs hu
    ρ.property hf


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin
end
