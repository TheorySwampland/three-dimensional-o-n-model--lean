module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Open
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Stack

/-! Recentring and literal dilation on an isolated child recover the same global scale as on every other child. -/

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

include hw in
theorem contract (i : Site) (r : ℝ) (w : Flow.Family) :
    Scaling.Selection.Letter.Period.Magnetic.Placement.place (fine m r i) (scale F a)
      (Slot.shrinkBy (scale F n) (translate (-(r • embed i)) w)) =
      Scaling.Selection.Letter.Period.Magnetic.Placement.place 0 (scale F (a+n)) w := by
  have hq : scale F a * scale F n = scale F (a+n) := by
    apply Subtype.ext
    change (scale F a).val * (scale F n).val = _
    rw [Slot.scale_val,Slot.scale_val,Slot.scale_val,pow_add,mul_inv]
  refine congrArg (fun z => (⟨w.1,z⟩ : Flow.Family)) ?_
  funext j
  change Scaling.Selection.Letter.Period.Magnetic.Placement.shift (fine m r i)
      (Item.scale (scale F a) (Item.scale (scale F n)
        (Scaling.Selection.Letter.Period.Magnetic.Placement.shift (-(r • embed i)) (w.2 j)))) =
    Scaling.Selection.Letter.Period.Magnetic.Placement.shift 0 (Item.scale (scale F (a+n)) (w.2 j))
  rw [Mark.scale_item,hq,Calibration.Parent.scale_shift,Calibration.Parent.shift_shift,
    Slot.scale_val,← hw,smul_neg,fine,neg_add_cancel]

def timed (m : ℕ) (H : ℝ) (D : Finset (Finset Site)) (n : ℕ) (X : Finset Site) :=
  if hi : X ∈ D ∧ Isolated m H D X then
    relabel (at_anchor hi.2.1).symm (stamp r (anchor X)
      (reduced B n (Bundle.recenter (anchor X) (relabel (at_anchor hi.2.1) (w X)))))
  else w X

theorem timed_single (hi : ({i} : Finset Site) ∈ D) (he : Isolated m H D {i}) :
    timed η w B m H D n {i} = stamp r i (reduced B n (Bundle.recenter i (w {i}))) := by
  have aux (j : Site) (hj : ({i} : Finset Site) = {j}) :
      relabel hj.symm (stamp r j (reduced B n (Bundle.recenter j (relabel hj (w {i}))))) =
      stamp r i (reduced B n (Bundle.recenter i (w {i}))) := by
    obtain rfl := singleton_injective hj
    rfl
  rw [timed,dite_eq_left ⟨hi,he⟩]
  exact aux _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint
end
