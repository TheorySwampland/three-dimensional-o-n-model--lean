module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Nodes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Merge

/-! Place an actual point in the fine chart, recentering precisely the isolated singletons. -/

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
open Shield.Final.Frozen (returnAt at_anchor adapt)
open Mark.Tree (nodes mem_nodes)
open Turn.Draw (Choice choices mem_choices assemble)

def relabel (e : X = Y) (w : Fiber F u r X) : Fiber F u r Y :=
  ⟨w.val,e ▸ w.property⟩

theorem relabel_point (e : X = Y) (w : Fiber F u r X) :
    cast (congrArg (Space F u r) e) (Support.point η w) = Support.point η (relabel e w) := by
  subst Y
  rfl

theorem return_point (e : X = {i}) (w : Fiber F u r X) :
    returnAt F u r e (Support.point η w) = Slot.point η (Bundle.recenter i (relabel e w)) := by
  subst X
  exact Bundle.home_point i w

def input (m : ℕ) (H : ℝ) (D : Finset (Finset Site)) (w : Fiber F u r X) :
    Fiber F u r (Register.source m H D X) :=
  if h : Isolated m H D X then
    relabel (show {0} = Register.source m H D X by rw [Register.source,ite_eq_left h])
      (Support.single r (Bundle.recenter (anchor X) (relabel (at_anchor h.1) w)))
  else
    relabel (show X = Register.source m H D X by rw [Register.source,ite_eq_right h]) w

theorem input_point (m : ℕ) (H : ℝ) (D : Finset (Finset Site)) (w : Fiber F u r X) :
    adapt (ContinuousLinearMap.id ℝ _) r m H D X (Support.point η w) =
      Support.point η (input m H D w) := by
  unfold adapt input
  split
  · rw [Shield.Final.Frozen.cast_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,return_point,Turn.single_point,
      relabel_point]
  rw [Shield.Final.Frozen.cast_apply,ContinuousLinearMap.id_apply,relabel_point]

def piece (a m : ℕ) (H : ℝ) (D : Finset (Finset Site)) (w : Fiber F u r X) :=
  Scaling.Selection.Letter.Period.Magnetic.Placement.place
    (Register.origin m H r D X) (Register.zoom F a m H D X) (input m H D w).val

theorem piece_eq (w : Fiber F u r X) :
    piece a m H D w = if Isolated m H D X then
      Scaling.Selection.Letter.Period.Magnetic.Placement.place (Register.fine m r (anchor X))
        (Slot.scale F a) (translate (-(r • embed (anchor X))) w.val)
      else Scaling.Selection.Letter.Period.Magnetic.Placement.place 0
        ⟨(Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ)⁻¹,
          inv_pos.mpr (Register.width_real m)⟩ w.val := by
  by_cases hi : Isolated m H D X
  · simp only [piece,Register.origin,Register.zoom,input,ite_eq_left hi,dite_eq_left hi]
    rfl
  simp only [piece,Register.origin,Register.zoom,input,ite_eq_right hi,dite_eq_right hi]
  rfl

theorem piece_same (hi : Isolated m H D X ↔ Isolated m H T X) (w : Fiber F u r X) :
    piece a m H D w = piece a m H T w := by
  rw [piece_eq,piece_eq,hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint
end
