module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Diamond.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Display

/-! Reading a passive word after a local move. The legality check is discharged by the full output, including for newly inserted test patterns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell

open MeasureTheory Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join mem_nodes)
open Network.Volume (Space)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Transfer.Bulk (Size)
open Acceleration.Start.Local (site region cap tone)
open Trace.Component (Remote)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {u r v b K : ℝ} {X U : Finset Site} {i : Site} {j : Item}
    {w z p : Flow.Family} {y : Space}
open Network.Flow.Room (of_fit)
open Trace.Component.Diamond (Gate Ready Natural)
open Transfer (openValue Values)
variable {q : Flow.Sphere} {n : ℕ} {W V : Values} {s : ℝ}
    {o' : Flow.Family}

def attach (F : Frame κ) (p : Flow.Family) (V : Values) : Values :=
  fun w => if FreePair F.protect F.ratio.val w p then V (Flow.join w p) else 0

theorem free_of_union (hz : Carrier F u r U z) (he : nodes z = nodes w ∪ nodes p)
    (hd : Disjoint (nodes w) (nodes p)) : FreePair F.protect F.ratio.val w p := by
  intro a b
  have ha : w.2 a ∈ nodes w := mem_nodes.mpr ⟨a,rfl⟩
  have hb : p.2 b ∈ nodes p := mem_nodes.mpr ⟨b,rfl⟩
  obtain ⟨i,hi⟩ := mem_nodes.mp (show w.2 a ∈ nodes z from he.symm ▸ mem_union_left _ ha)
  obtain ⟨j,hj⟩ := mem_nodes.mp (show p.2 b ∈ nodes z from he.symm ▸ mem_union_right _ hb)
  rw [← hi,← hj]
  apply hz.1
  rintro rfl
  exact disjoint_left.mp hd ha ((hi.symm.trans hj).symm ▸ hb)

theorem separated (hf : Fit F) (hz : Carrier F u r U (Flow.join z p)) :
    Disjoint (nodes z) (nodes p) := by
  refine disjoint_left.mpr fun j hj hp => ?_
  obtain ⟨i,rfl⟩ := mem_nodes.mp hj
  obtain ⟨k,hk⟩ := mem_nodes.mp hp
  have he : (Flow.join z p).2 (i.castAdd p.1) = (Flow.join z p).2 (k.natAdd z.1) :=
    (Fin.append_left ..).trans (hk.symm.trans (Fin.append_right ..).symm)
  have h := Network.Flow.Mark.Tree.injective (w := Flow.join z p) hf.one F.ratio_ge hz.1 he
  have h' := congrArg Fin.val h
  simp only [Fin.val_castAdd,Fin.val_natAdd] at h'
  omega

theorem evaluate (hV : Natural F u r U V) (hw : Carrier F u r U w)
    (hp : Carrier F u r U p) (hz : Carrier F u r U z)
    (he : nodes z = nodes w ∪ nodes p) (hd : Disjoint (nodes w) (nodes p)) :
    V z = Cell.attach F p V w := by
  have hf := free_of_union hz he hd
  rw [Cell.attach,ite_eq_left hf]
  exact hV _ _ hz (Acceleration.Support.joined hw hp hf) (he.trans (nodes_join w p).symm)

theorem separate_shoot (hf : Fit F) (hz : Carrier F u r U (Flow.join z o'))
    (he : nodes z = nodes w ∪ nodes p) (hd : Disjoint (nodes w) (nodes p)) :
    Disjoint (nodes (Flow.join w o')) (nodes p) := by
  rw [nodes_join]
  refine disjoint_union_left.mpr ⟨hd,?_⟩
  have h := separated hf hz
  rw [he] at h
  exact (disjoint_union_left.mp h).2.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell
end
