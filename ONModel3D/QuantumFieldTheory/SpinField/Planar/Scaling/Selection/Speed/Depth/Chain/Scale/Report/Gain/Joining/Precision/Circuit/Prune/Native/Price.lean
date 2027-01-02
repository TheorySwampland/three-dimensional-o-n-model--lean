module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Native.Gap

/-! Pay a translated terminal graph directly from its native slot. -/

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

variable {G : Frame κ} (M₁ : Model G) {η : Wide} {c : ℝ}
    (he : G.ratio.val = F.ratio.val) (hu : 32^3*M₁.loss ≤ η.val)
    (hc : M₁.cost ≤ F.cost * exp (η.val-M₁.loss))
    (hm : |c| * M₁.mark ≤ markPrice F.ratio.val * exp (η.val-M₁.loss))

include he hu in
theorem size_le :
    (η.val-M₁.loss) * (((p i).val.1:ℝ)+Flow.count (p i).val.2) +
      M₁.loss * Seed.Cap.Occupied.History.size G (cut m j r q i) (A₀) ≤
      η.val * Slot.size F (p i).val :=
  registered_size_le (atom_length pole hz p) (atom_count pole hz p)
    (gap pole hz p g hr hq hw hi) M₁ he hu

include he hu hc hm in
theorem price :
    |c|^Flow.count (A₀).word.2 * native M₁ (cut m j r q i) (A₀) ≤
      Slot.price F η.val (p i).val :=
  registered_price (atom_length pole hz p) (atom_count pole hz p)
    (gap pole hz p g hr hq hw hi) M₁ he hu hc hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct.Bead
end
