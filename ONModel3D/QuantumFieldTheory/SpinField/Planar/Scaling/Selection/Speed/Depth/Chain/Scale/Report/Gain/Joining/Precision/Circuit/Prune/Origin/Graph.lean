module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin.Frame

/-! The observed slot is one chart image of its original diagram, with the same number of legs and marks. -/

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
local notation "L₀" => lens g s a
local notation "W₀" => word a z
local notation "q₀" => ((0,s) : Sphere)

def slot := Graph.single pole hz
  (Placement.place (lens g s a).1 (lens g s a).2 (word a z))

local notation "S₀" => slot g s pole hz a z

theorem slot_eq : S₀ = Graph.single pole hz (S₀).word := rfl

theorem slot_length : (S₀).word.1 = (W₀).1 := rfl

theorem slot_count : Flow.count (S₀).word.2 = Flow.count (W₀).2 := by
  change Flow.count (Placement.shift (L₀).1 ∘ (Item.scale (L₀).2 ∘ (W₀).2)) = _
  exact (show Flow.count (Placement.shift (L₀).1 ∘ (Item.scale (L₀).2 ∘ (W₀).2)) =
    Flow.count (Item.scale (L₀).2 ∘ (W₀).2) from
    sum_congr rfl fun _ _ => Placement.marks_shift _ _).trans (count_scale _ _)

theorem legal : Legal F.protect F.ratio.val (S₀).word.2 :=
  Placement.legal_place (L₀).1 (L₀).2 (valid a z).1

include l in
theorem tuned (hs : ∃ p : ℤ, s.val = F.period^p) : F.Tuned (S₀).word :=
  Placement.tuned_place (L₀).1 (L₀).2 (lattice g l s a hs).choose_spec (valid a z).2

theorem nodes_slot :
    nodes (S₀).word = (spot g a z).image (act q₀) := by
  change nodes (Placement.place (L₀).1 (L₀).2 (W₀)) = _
  rw [Initial.Place.nodes L₀,raw,image_image]
  exact congrArg (fun f => (nodes (W₀)).image f)
    (funext fun i => (act_compose q₀ (nativeFrame g a) i).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin
end
