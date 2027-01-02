module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Trade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Raw.Surface

/-! Remove the label and both width charges in a single bounded map. Its action on each valid graph is the unmodified physical atom. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Projection.Registration
open Spherical.Projection.Registration.Arm (Anchor)
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Critical (Spacing)
open Letter.Period.Magnetic (N)
open Spherical.Projection.Footprint (realize SeedPair)
open Network.Flow.Slot (Mass Local)
open Mark (negative)
open Mark.Orbit (polarity push)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology
open Filter Finset

variable {κ : Type} {F : Frame κ}
    {δ K u s : ℝ} {θ : Wide}

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000


variable {I Z : Type}
    (M : Model F) (n : ℕ) (y : Activation.Label I Z)
local notation "W" => Surface.State I Z M n
local notation "σ" => 1/(n:ℝ)
local notation "V" => M.Valid Cell.center (σ) (univ : Finset (Cell n))

open Spherical.Pressure.Convolution (Pulls)
open Spherical.Pressure.Convolution.Raw.Surface (erase erase_pulls erase_raw)
variable {a : Wide} (ha : M.loss ≤ a.val) (hh : a.val ≤ θ.val)

def flatten (a θ : Wide) (ha : M.loss ≤ a.val) : N Graph →L[ℝ] N Graph :=
  ((erase M n a ha).comp (lower a θ)).comp (load M n y)

theorem flatten_pulls : Pulls (flatten M n y a θ ha) := by
  have h₀ : Pulls (load M n y) := fun T => load_test M n y T
  have h₁ : Pulls (lower (M := M) (m := n) (I := I) (Z := Z) a θ) := by
    intro T
    exact ⟨N.pull id (Surface.relax a θ) measurable_id (Surface.relax_measurable a θ)
      zero_le_one (Surface.relax_le a θ) T,fun _ => rfl⟩
  exact ((erase_pulls (I := I) (Z := Z) (n := n) ha).comp h₁).comp h₀

variable {M} {g : Graph} (ht : M.loss ≤ θ.val)
include hh in
theorem flatten_atom (hg : V g) : flatten M n y a θ ha ((model ht).raw (σ) g) = M.raw (σ) g := by
  rw [flatten,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,load_atom ht n y hg]
  change erase M n a ha (lower a θ (atom θ ((y,⟨g,hg⟩) : W))) = _
  rw [lower_atom hh]
  exact erase_raw ha _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
