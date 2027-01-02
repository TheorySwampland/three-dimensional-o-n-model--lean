module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Frequency

/-! Every unstopped word has the same nodes in the terminal and cylinder layouts, with a common change of scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board

open Network Network.Flow Finset Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open Exterior (Reading Separation)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v w r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y Z : Finset Site} {O : Family}

set_option maxHeartbeats 900000
open Register (Packet)
open Parent (Length Entries)
open Cluster (Scheme site)
variable {H δ : ℝ} {m n : ℕ} {A : Type} [Fintype A] {B : Finset Site}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)
open Critical (Spacing)
open Letter.Period.Magnetic.Recovery.Seed (frameAt act_compose slot_nodes)
open Initial.Place (compose)
open Slot (Local)

variable (hp : 0 < u)

def dilation (B : Finset Site) : Sphere :=
  (0,⟨r / (Cylinder.unit F B hp).val,div_pos g.geometry.step
    (Cylinder.unit F B hp).property⟩)

theorem frame (i : Fin B.card) :
    compose (dilation g hp B) (frameAt (Cylinder.layout F B hp g.small) i) =
      ((Raise.ordinary g l.small l.lattice B).center i,
        (Raise.ordinary g l.small l.lattice B).scale i) := by
  apply Prod.ext
  · change 0 + (r / (Cylinder.unit F B hp).val) •
      ((Cylinder.unit F B hp).val • embed (B.equivFin.symm i).val) =
        r • embed (B.equivFin.symm i).val
    rw [zero_add,smul_smul,div_mul_cancel₀ _ (Cylinder.unit F B hp).property.ne']
  exact Subtype.ext (div_mul_cancel₀ _ (Cylinder.unit F B hp).property.ne')

def prepared (x : Fin B.card → Slot.Local F u) :=
  (Raise.ordinary g l.small l.lattice B).assemble (fun i => Support.single r (x i))

theorem prepared_nodes (x : Fin B.card → Slot.Local F u) :
    (nodes ((Cylinder.layout F B hp g.small).assemble x).val).image
      (act (dilation g hp B)) = nodes (prepared (B := B) g l x).val := by
  unfold prepared
  ext z
  rw [mem_image,Turn.assembled]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨i,b,hb,rfl⟩ := (slot_nodes ..).mp ha
    rw [act_compose,frame (B := B) g l hp i]
    exact ⟨i,mem_image_of_mem _ hb⟩
  rintro ⟨i,hi⟩
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
  refine ⟨_,(slot_nodes ..).mpr ⟨i,b,hb,rfl⟩,?_⟩
  rw [act_compose,frame (B := B) g l hp i]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
