module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Exterior

/-! Reinsert an arbitrary local point in that chart and recover the exact global node set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint

open Finset Filter Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Register (Packet Isolated anchor)
open Acceleration.Cluster (Scheme site castMap)
open Shield.Final.Frozen (Row points)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update_self update_of_ne)
open Slot (Mass)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {a m n : ℕ}
    {X Y : Finset Site} {D S T : Finset (Finset Site)} {i : Site}
    (η : Wide) {f : Row F u r → ℝ}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

open Scaling.Selection.Letter.Period.Magnetic.Placement (stack translate)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Valid stack_mem)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Shield.Final.Frozen (returnAt at_anchor adapt rows)
open Mark.Tree (nodes mem_nodes)
open Turn.Draw (Choice choices mem_choices assemble)

variable (g : Scheme F u r H δ m a) (w : ∀ X, Fiber F u r X)
    (h : Packet H D) (hT : Packet H T) (c : Choice m H S T)

local notation "Id₀" => (ContinuousLinearMap.id ℝ (Mass F u))

open QFTInfra.Foundation (radius)
open Acceleration.Register (fine)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Invariant act Clear)
open Slot (scale)

open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (restore)
open Mark.Tree (nodes_join)

def stamp (r : ℝ) (i : Site) (p : Slot.Local F u) : Fiber F u r {i} :=
  Start.relocate i (Support.single r p)

theorem piece_stamp (hi : Isolated m H D {i}) (r : ℝ) (a : ℕ) (p : Slot.Local F u) :
    nodes (piece a m H D (stamp r i p)) = (nodes p.val).image (act (frame F r a m i)) := by
  rw [piece_eq,ite_eq_left hi,Register.anchor_singleton]
  change nodes (Scaling.Selection.Letter.Period.Magnetic.Placement.place _ _
    (translate (-(r • embed i)) (translate (r • embed i) p.val))) = _
  rw [Bundle.shift_cancel]
  exact Scaling.Selection.Letter.Period.Magnetic.Initial.Place.nodes (frame F r a m i) p.val

theorem stamp_nodes (hX : ({i} : Finset Site) ∈ D) (hi : Isolated m H D {i})
    (a : ℕ) (p : Slot.Local F u) :
    nodes (placed (Function.update w {i} (stamp r i p)) h a m) =
      nodes (outside w h i a m) ∪ (nodes p.val).image (act (frame F r a m i)) := by
  ext b
  rw [placed_nodes,mem_union,outside_nodes,← piece_stamp hi]
  constructor
  · rintro ⟨X,hY,hb⟩
    by_cases he : X = {i}
    · subst X
      exact Or.inr (by rwa [update_self] at hb)
    exact Or.inl ⟨X,hY,he,by rwa [update_of_ne he] at hb⟩
  rintro (⟨X,hY,he,hb⟩|hb)
  · exact ⟨X,hY,by rwa [update_of_ne he]⟩
  exact ⟨_,hX,by rwa [update_self]⟩

theorem open_nodes (hX : ({i} : Finset Site) ∈ D) (hi : Isolated m H D {i})
    (a : ℕ) (p : Slot.Local F u) :
    (nodes (Flow.join (exterior w h i a m) p.val)).image (act (frame F r a m i)) =
      nodes (placed (Function.update w {i} (stamp r i p)) h a m) := by
  rw [stamp_nodes w h hX hi,nodes_join,image_union,exterior,Scaling.Selection.Letter.Period.Magnetic.Initial.Place.restore (frame F r a m i)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint
end
