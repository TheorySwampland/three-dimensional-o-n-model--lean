module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin.Native

/-! Control the gap of a translated physical slot by its own diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct.Bead

open Finset Network Network.Flow
open Letter.Period.Magnetic
open Initial.Place (act)
open Mark.Tree (nodes mem_nodes)
open Spherical
open Spherical.Mixed (Graph)
open Critical (Spacing)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Cluster (Scheme)
open Frozen.Native (Sample Location frame center sizeAt)
open Frozen.Native.Anchor (Room)
open Fair (SlotIndex)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ B : ℝ} {m j n : ℕ}
    {L : Finset SlotIndex} {M : Finset Site}
    {q : Sphere} (pole : Atlas.Space) (hz : ‖pole‖ = 1)
    (p : Sample F u r) {i : SlotIndex}

set_option maxHeartbeats 1200000

local notation "A₀" => atom m j q pole hz p i
local notation "L₀" => lens m j q i

open Precision.Circuit.Prune.Origin (placed_gap registered_size_le registered_price)
open Seed.Cap.Occupied.History (native)
open Spherical.Projection.Registration (Model)
open Real (exp)

variable (g : Scheme F u r H δ m n)
    (hr : r ≤ 1) (hq : Room F m j u r L q B) (hw : B ≤ 1) (hi : i ∈ L)

include g hr hq hw hi

theorem gap : (A₀).gap (cut m j r q i) ≤ 32^3*gaps (p i).val.2 2 :=
  placed_gap pole hz (L₀) (p i).val (bound pole hz p g hq hw hi)
    (cut_pos m j g.geometry.step q i).le (cut_small m j hr hq.small i) (cut_fine m j hr q i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct.Bead
end
