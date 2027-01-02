module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Cylinder

/-! Identify the original multilinear observation with the unpriced initial measurement before activating any sites. The change of display is proved by the actual common dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Support (Space Fiber)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v w r : ℝ} {X Y Z : Finset Site} {η : Wide}

open Precision.Circuit.Action (Uses)
open Precision.Circuit
open Scaling.Selection.Letter.Period.Magnetic
open Initial.Place (act)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {a : Space F u r X} {b : Space F v r Y}
    {p q : Site → Space F (r/2) r {0}}
set_option maxHeartbeats 950000

open Joining.Precision
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (empty_join)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed (slot_nodes frameAt act_compose)
open Initial.Place (compose Invariant)
open Joining.Precision.Visit (dilation dilation_mul)

variable {M L ℓ : ℕ} {o : F.Tables}
    {hA : 1 ≤ F.protect} {hs : (Slot.scale F ℓ).val/2 < 1/2}
    {O : ContinuousMultilinearMap ℝ (fun _ : ↥(box M) =>
      Space F ((Slot.scale F ℓ).val/2) (Slot.scale F ℓ).val {0}) ℝ}

local notation "r₀" => Subtype.val (Slot.scale F ℓ)

set_option maxHeartbeats 1500000 in
theorem probe {T : Space F u (r₀) (box M) →L[ℝ] ℝ}
    {p : Site → Space F ((r₀)/2) (r₀) {0}} {a : Space F u (r₀) (box M)}
    (hO : Probe.Direct η hA o ℓ hs M O)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hT : Circuit.Exterior.Reading η o Placement.empty T) (ha : Arranged η p a) :
    T a = O (fun i => p i.val) := by
  obtain ⟨f,hf,rfl,hf'⟩ := ha
  obtain ⟨L,hV,hd,hp,hv,rfl⟩ := hO
  let d := Joining.Precision.Visit.chartLayout ℓ hV hd hp (Joining.Precision.Visit.border hV)
  let R := Cylinder.read hA hv η o (F.slice o η.width)
  change T (f p) = R (chart (X := box M) d η hA hs p)
  refine Action.read (P := fun _ : Site => Fiber F ((r₀)/2) (r₀) {0})
    (fun _ => Support.unit F ((r₀)/2) (r₀) {0}) (fun _ => Support.point η)
    (fun _ _ _ => Parent.on_points η) hf (chart_uses (X := box M) d η hA hs (r₀))
    hT.tested (Joining.Precision.Visit.cylinder_tested hA hv η o) ?_ p
  intro x
  obtain ⟨y,hy,he⟩ := hf' x
  rw [hy,hT.point,empty_join,chart_point,Cylinder.read_point,F.put_slice]
  let hh := d.assemble (fun i => Support.slot (x ((box M).equivFin.symm i).val))
  refine hi (0,dilation F ℓ L) _ _ ⟨y.property.1,y.property.2.1⟩
    ⟨hh.property.1,hh.property.2.1⟩ ?_
  rw [he]
  exact chart_nodes hV hd hp x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
