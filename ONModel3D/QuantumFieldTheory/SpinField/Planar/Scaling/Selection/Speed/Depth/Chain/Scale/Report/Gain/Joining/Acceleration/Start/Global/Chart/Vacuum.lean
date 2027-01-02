module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Discount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Program

/-! The usual spherical price is the price with an empty spectator cloud. All one-step bounds for unlabelled rows can therefore use the retained-cloud estimate directly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart

open Network Network.Flow
open Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical Spherical.Projection
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology

variable {κ I Z : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {η θ a b : Wide} {B : ℝ}
local notation "Y" => Cell n
local notation "V" => Surface.Chart M n
local notation "W" => Surface.State I Z M n
local notation "D" => 1/(n:ℝ)
local notation "U" => Surface.State (Cell n) Unit M n
set_option maxHeartbeats 1600000

def noPoints : Empty → Atlas.Space := Empty.elim
def noHeights : Empty → ℝ := Empty.elim

theorem noHeights_pos : ∀ i, 0 < noHeights i := fun i => i.elim

theorem noGap (s : ℝ) : Atlas.Gap.total noPoints noHeights s = 0 := by
  simp [Atlas.Gap.total,Atlas.Gap.density,Atlas.Gap.mass,Atlas.Gap.cover]

theorem noCloud (M : Model F) (s : ℝ) (a : Wide) (g : Graph) :
    Background.price M noPoints noHeights s a g = Surface.price M s a g := by
  refine le_antisymm (Background.price_le M noPoints noHeights s a g noHeights_pos) ?_
  simpa only [noGap,mul_zero,Real.exp_zero,one_mul] using
    Background.full_le M noPoints noHeights s a g noHeights_pos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
