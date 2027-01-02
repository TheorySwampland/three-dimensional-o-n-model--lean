module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin.Near

/-! Compare the low spherical gap at each actual slot scale to the cost of its original diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin

open Finset Network Network.Flow Acceleration Calibration
open Letter.Period.Magnetic
open Initial.Place (act compose Valid)
open Recovery.Seed (act_compose)
open Support (Fiber)
open Slot (Local)
open Mark.Tree (nodes mem_nodes)
open Critical (Spacing)
open Display (step spacing frame Window)
open Circuit.Action (Port)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Spherical
open Spherical.Mixed (Graph)
open scoped Classical

variable {κ ι : Type} {F G : Frame κ} {u r H δ w : ℝ} {m n : ℕ}
    (g : Cluster.Scheme F u r H δ m n)
    (l : Parent.Length F u r δ)
    (s : Spacing) (pole : Atlas.Space) (hz : ‖pole‖ = 1)
    (a : Route) (z : Atom F u (r*(1/2+δ)) r a)
    {B : Finset Site} {D : ι → Route}

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1150000
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter.Activation.Route.Trace.Chart (unit_lower)
open Real (exp)
variable (W : Window F (r*(1/2+δ)) r w B s) (hw : w ≤ 1) (h : Region g D B)
    (i : ι) (x : Atom F u (r*(1/2+δ)) r (D i))
local notation "Y₀" => slot g s pole hz (D i) x
local notation "L₁" => lens g s (D i)
local notation "W₁" => word (D i) x
local notation "C₁" => cut g s (D i)
include l W hw h

theorem gap : (Y₀).gap (C₁) ≤ 32^3 * gaps (W₁).2 2 := by
  exact placed_gap pole hz (L₁) (W₁) (bound g s pole hz W hw h i x)
    (cut_pos g s _).le (cut_small g l s _ W.small) (cut_fine g l s _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin
end
