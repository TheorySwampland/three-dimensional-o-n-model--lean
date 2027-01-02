module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin.Native

/-! Pay every charged slot, at its birth scale, without a separate price for empty diagrams. -/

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
open Seed.Cap.Occupied.History (native)
open Real (exp)
variable (W : Window F (r*(1/2+δ)) r w B s) (hw : w ≤ 1) (h : Region g D B)
    (i : ι) (x : Atom F u (r*(1/2+δ)) r (D i))
local notation "Y₀" => slot g s pole hz (D i) x
local notation "L₁" => lens g s (D i)
local notation "W₁" => word (D i) x
local notation "C₁" => cut g s (D i)
include l W hw h

variable (M : Model G) {η : Wide} {c : ℝ}
    (hr : G.ratio.val = F.ratio.val) (hu : 32^3*M.loss ≤ η.val)
    (hc : M.cost ≤ F.cost * exp (η.val-M.loss))
    (hm : |c| * M.mark ≤ markPrice F.ratio.val * exp (η.val-M.loss))

include hr hu in
theorem size_le :
    (η.val-M.loss) * (((W₁).1:ℝ)+Flow.count (W₁).2) +
      M.loss * Seed.Cap.Occupied.History.size G (C₁) (Y₀) ≤
      η.val * Slot.size F (W₁) := by
  exact registered_size_le (slot_length g s pole hz (D i) x)
    (slot_count g s pole hz (D i) x) (gap g l s pole hz W hw h i x) M hr hu

include hr hu hc hm in
theorem price :
    |c|^Flow.count (Y₀).word.2 * native M (C₁) (Y₀) ≤
      Prune.charge η (D i) x := by
  rw [charge_word]
  exact registered_price (slot_length g s pole hz (D i) x)
    (slot_count g s pole hz (D i) x) (gap g l s pole hz W hw h i x) M hr hu hc hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin
end
