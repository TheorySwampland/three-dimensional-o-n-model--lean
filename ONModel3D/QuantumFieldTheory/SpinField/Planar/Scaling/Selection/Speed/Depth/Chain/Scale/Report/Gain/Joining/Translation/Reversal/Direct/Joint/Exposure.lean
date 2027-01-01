module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Open
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Replace

/-! The exterior of a true packet gives the tested singleton identity for arbitrary local points. -/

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

theorem points_stamp (i : Site) (p : Slot.Local F u) :
    Function.update (points η w) {i} (place F u r i (Slot.point η p)) =
      points η (Function.update w {i} (stamp r i p)) := by
  funext X
  by_cases he : X = {i}
  · subst X
    rw [update_self,points,update_self,place_point]
    rfl
  rw [update_of_ne he,points,points,update_of_ne he]

theorem exposure (hf : Fit F) (hu : 1/3 ≤ u)
    {v : Stack.Tape} {V : Flow.Family → ℝ} (hv : Stack.Matches F η v V)
    (hi : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant F V) :
    Exposed F m H (assemble c) η V (raw η g hT c v) := by
  intro i hX hl w
  have hD := Shield.Final.Fair.packet g.geometry hT c
  have he := exposed g w hD hu hl
  refine ⟨_,he,1,fun p => ?_⟩
  rw [one_mul,points_stamp,raw_points η g _ hT c hv hi]
  have hh : Valid F (Flow.join (exterior w hD i a m) p.val) :=
    ⟨he.join hf g.small p.property,Slot.tuned_join F he.tuned p.property.2.1⟩
  exact (hi _ _ _ hh (valid g _ hD) (open_nodes w hD hX hl a p)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint
end
