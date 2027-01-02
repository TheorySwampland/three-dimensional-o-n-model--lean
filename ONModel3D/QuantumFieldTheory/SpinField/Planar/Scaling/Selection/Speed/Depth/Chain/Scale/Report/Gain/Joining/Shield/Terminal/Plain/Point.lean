module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Plain.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Single

/-! With an empty exterior the physical read of an assembled ordinary word agrees pointwise with the magnetic cylinder. -/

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

variable {T : Space F (r*u) r B →L[ℝ] ℝ}
    (ht : Reading η o Placement.empty T)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

theorem outside_empty (F : Frame κ) (v r : ℝ) (U : Finset Site) :
    Separation F v r U Placement.empty :=
  ⟨⟨fun {i} => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun _ _ i => Fin.elim0 i⟩

theorem vacant_nodes : nodes Placement.empty = ∅ := by
  ext x
  simp only [mem_nodes,notMem_empty,iff_false]
  rintro ⟨i,_⟩
  exact Fin.elim0 i

def sites (η : Wide) {B : Finset Site} (x : Fin B.card → Mass F u) : Space F (r*u) r B :=
  (Raise.ordinary g l.small l.lattice B).product η g.protect g.small
    (fun i => Support.toSingle r (x i))

theorem sites_point (x : Fin B.card → Slot.Local F u) :
    sites (B := B) g l η (Slot.point η ∘ x) =
      Support.point η (prepared (B := B) g l x) := by
  simp only [sites,Function.comp_apply,Turn.single_point]
  exact Support.Layout.product_point _ _ _ _ _

include ht hi in
theorem sites_value (x : Fin B.card → Slot.Local F u) :
    T (sites (B := B) g l η (Slot.point η ∘ x)) =
      Flow.value F.cost F.period_pos o η.width
        ((Cylinder.layout F B hp g.small).assemble x).val := by
  rw [sites_point,ht.point]
  let y := (Cylinder.layout F B hp g.small).assemble x
  refine (hi (dilation g hp B) _ _ ⟨y.property.1,y.property.2.1⟩
    ((outside_empty F (r*u) r B).join g.protect (prepared (B := B) g l x)) ?_).symm
  rw [nodes_join,vacant_nodes,empty_union]
  exact prepared_nodes (B := B) g l hp x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
