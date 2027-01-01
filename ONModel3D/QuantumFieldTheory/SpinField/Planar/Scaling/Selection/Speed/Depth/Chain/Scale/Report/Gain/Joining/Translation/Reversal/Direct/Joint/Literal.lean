module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Scale

/-! Replacing the isolated lifts by geometric contractions dilates the entire tuple by precisely one lattice period. -/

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

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Window (shrink shrink_point reduced)

variable {γ : ℝ} (B : Slot.Room F u η γ)
    (hw : (width m:ℝ) = F.ratio.val^(a+n))

theorem timed_points :
    change m H D (shrink B n) (points η w) = points η (timed η w B m H D n) := by
  funext X
  by_cases hi : X ∈ D ∧ Isolated m H D X
  · obtain ⟨i,rfl⟩ := card_eq_one.mp hi.2.1
    rw [changed hi.1 hi.2,points,Bundle.home_point,shrink_point,place_point,points,timed_single η w B hi.1 hi.2]
    rfl
  rw [change,dite_eq_right hi,points,points,timed,dite_eq_right hi]

include hw in
theorem timed_piece (hX : X ∈ D) :
    piece a m H D (timed η w B m H D n X) =
      Scaling.Selection.Letter.Period.Magnetic.Placement.place 0 (scale F (a+n)) (w X).val := by
  by_cases hi : Isolated m H D X
  · obtain ⟨i,rfl⟩ := card_eq_one.mp hi.1
    rw [timed_single η w B hX hi,piece_eq,ite_eq_left hi,Register.anchor_singleton]
    change Scaling.Selection.Letter.Period.Magnetic.Placement.place _ _
      (translate (-(r • embed i)) (translate (r • embed i)
        (reduced B n (Bundle.recenter i (w {i}))).val)) = _
    rw [Bundle.shift_cancel]
    exact contract hw i r (w {i}).val
  have he : (⟨(width m:ℝ)⁻¹,inv_pos.mpr (Register.width_real m)⟩ : Critical.Spacing) =
      scale F (a+n) := Subtype.ext (by rw [Slot.scale_val]; exact congrArg Inv.inv hw)
  rw [piece_eq,ite_eq_right hi,he,timed,dite_eq_right (fun h => hi h.2)]

include hw in
theorem timed_graph :
    placed (timed η w B m H D n) h a m =
      Scaling.Selection.Letter.Period.Magnetic.Placement.place 0 (scale F (a+n)) (Stack.combined h w) := by
  rw [placed,Stack.combined,Precision.Chart.Child.place_stack]
  exact congrArg stack (funext fun i => timed_piece η w B hw (h.enumerate i).property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint
end
