module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Retained

/-! A product law on disjoint active blocks can be tested against any rendering of their two original ports. -/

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

open Precision.Circuit
open Precision.Circuit.Action (Atom Port Uses Input Rendered)
open Register (support lattice)
open Translation.Packet (packets mem_packets)

variable {H δ : ℝ} {m n : ℕ} {B : Finset Site} {D : Finset (Finset Site)}
    (g : Cluster.Scheme F u r H δ m n) (η : Wide)

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1100000

variable {T : Finset Site}
    (a : ∀ X : Finset Site, X ⊆ T → Space F (r*(1/2+δ)) r X)
    (z : Input F u (r*(1/2+δ)) r B)

def Splits : Prop :=
  ∀ X Y : Finset Site, ∀ hX : X ⊆ T, ∀ hY : Y ⊆ T,
    ∀ ha : (lattice H).Apart X Y,
      Same η (a (X ∪ Y) (union_subset hX hY))
        ((Board.active_room g ha).glue η (a X hX) (a Y hY))

variable {g η a z}

theorem block_add (hs : Splits g η a) (hZ : Z ⊆ T) (hY : Y ⊆ T)
    (ha : (lattice H).Apart Z Y) (he : Z ∪ Y = X)
    {S : Finset Port} (hd : Port.group Z ∉ S)
    {b : Input F u (r*(1/2+δ)) r B → Space F (r*(1/2+δ)) r Y}
    {p : Input F u (r*(1/2+δ)) r B → Space F (r*(1/2+δ)) r X}
    (hb : Rendered g η id S b) (hp : Rendered g η id (insert (Port.group Z) S) p)
    (hz : Same η (a Z hZ) (z (.group Z))) (ht : Same η (a Y hY) (b z)) (hX : X ⊆ T) :
    Same η (a X hX) (p z) := by
  subst X
  refine (hs Z Y hZ hY ha).trans ?_
  refine (glue_left (Board.active_room g ha) η (a Y hY) hz).trans ?_
  refine (glue_right (Board.active_room g ha) η (z (.group Z)) ht).trans ?_
  have h := (render_group (B := B) g η Z).glue hb
    (disjoint_singleton_left.mpr hd) (Board.active_room g ha)
  rw [singleton_union] at h
  exact compare h hp z

theorem block_unit (hu : Same η (a ∅ (empty_subset T))
    (Support.point η (Support.unit F (v₀) r ∅))) (he : X = ∅)
    {p : Input F u (r*(1/2+δ)) r B → Space F (r*(1/2+δ)) r X}
    (hp : Rendered g η id ∅ p) (hX : X ⊆ T) :
    Same η (a X hX) (p z) := by
  subst X
  exact hu.trans (compare (render_unit g η) hp z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
