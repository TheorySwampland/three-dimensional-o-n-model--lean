module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Render
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Rebase.Read

/-! Changing lattice coordinates transforms every recorded input atom by the same physical homothety. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action

open Finset Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Function (update update_self update_of_ne update_eq_self)
open Calibration
open Support (Space Fiber Layout)
open Register (Packet lattice)
open Board (RoomFor)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u v r w s H δ : ℝ} {B U X Y Z : Finset Site}
    {D : Finset (Finset Site)} {m n : ℕ} (g : Cluster.Scheme F u r H δ m n)
    (l : Parent.Length F u r δ) (η : Wide)

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1100000
open Mark.Tree (nodes mem_nodes nodes_join)
open Letter.Period.Magnetic
open Stress.Fixed.Construction.Mesh.Root (embed)
open Exterior (Reading Separation)
open Initial.Place (Invariant act)
variable {S R : Finset Port} {f : Item → Item}
    {a : Input F u (r*(1/2+δ)) r B → Space F w r X}
    {b : Input F u (r*(1/2+δ)) r B → Space F s r Y}
open Stress.Fixed.Construction.Mesh.Root
open Letter.Period.Magnetic.Report (tile)
open Rebase (Inside)
open Turn
open Raise (Covered)
open Board (available vacant)

def moved (F : Frame κ) (m : ℕ) : Item → Item := act (0,tile F m 0)

theorem placed (hx : Inside m r δ X Y) (z : Fiber F (v₀) r X) :
    nodes ((Rebase.layout g hx).assemble (fun _ => z)).val =
      (nodes z.val).image (moved F m) := by
  rw [Rebase.geometry]
  exact Initial.Place.nodes (0,tile F m 0) _

variable {g η}

theorem Rendered.rise {a : Input F u (r*(1/2+δ)) r B → Space F (r*(1/2+δ)) r X}
    (ha : Rendered g η id S a) (hx : Inside m r δ X Y) :
    Rendered g η (moved F m) S (fun z => Rebase.rise g η hx (a z)) := by
  refine ⟨ha.uses.move _ (fun _ => Rebase.tested g η hx),fun x => ?_⟩
  obtain ⟨z,hz,hn⟩ := ha.points x
  refine ⟨(Rebase.layout g hx).assemble (fun _ => z),by rw [hz,Rebase.rises],?_⟩
  rw [placed,hn,trace,image_id]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action
end
