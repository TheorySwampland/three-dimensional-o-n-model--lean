module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free.Assembly

/-! Enumerate the atomic nodes of the free packet at the parent
origin. The empty occupied input contributes no nodes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free

open Network Network.Flow Acceleration Function Finset
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid)
open Report (tile zone)
open Slot (Local Mass point)
open Support (Fiber Space)
open Cluster (Scheme)
open Precision.Raise (child_free child_cover carry whole attach mix)
open Mark.Tree (nodes)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {m n : ℕ}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)
    (z : Site) (S : Finset (Grid m))

local notation "B" => grid z S
local notation "v" => r*(1/2+δ)

def idle (x : Fin (grid z S).card → Local F u) :=
  (Precision.Raise.ordinary g l.small l.lattice B).assemble
    (fun i => Support.single r (x i))

def atom (x : Fin (grid z S).card → Local F u) :=
  (whole g (packet H) (output m z) (child_cover S {z} ∅)).assemble
    (fun _ => mix g l.edge (child_free S {z} ∅)
      (Support.unit F (v) r (Register.support ∅),idle g l z S x))

set_option maxHeartbeats 1200000 in
theorem point_build (η : Wide) (x : Fin (grid z S).card → Local F u) :
    build g l η z S (point η ∘ x) = Support.point η (atom g l z S x) := by
  simp only [build,comp_apply,Turn.single_point]
  rw [Support.Layout.product_point]
  refine Eq.trans (congrArg (stage g η z S) (attach_point g η l.edge (child_free S {z} ∅)
    (Support.unit F (v) r (Register.support ∅)) (idle g l z S x))) ?_
  rw [stage,Precision.Raise.carry_apply]
  exact Support.Layout.product_point (whole g (packet H) (output m z) (child_cover S {z} ∅))
    η g.protect (g.room.trans_lt g.small) (fun _ => mix g l.edge (child_free S {z} ∅)
    (Support.unit F (v) r (Register.support ∅),idle g l z S x))

theorem atom_nodes (x : Fin (grid z S).card → Local F u) :
    nodes (Bundle.recenter z (atom g l z S x)).val =
      (nodes (idle g l z S x).val).image (position F r z m) := by
  let L := whole g (packet H) (output m z) (child_cover S {z} ∅)
  let y := mix g l.edge (child_free S {z} ∅)
    (Support.unit F (v) r (Register.support ∅),idle g l z S x)
  change nodes (Placement.translate (-(r • embed z)) (Placement.stack (L.family (fun _ => y)))) = _
  rw [Support.stack_one,Support.Layout.family,Support.translate_place]
  have he : L.scale 0 = tile F m 0 := Subtype.ext (Report.tile_zero (F := F) (m := m)).symm
  rw [he,show L.center 0 = 0 from rfl,zero_add]
  have he' : nodes y.val = nodes (idle g l z S x).val := by
    change nodes (Flow.join Placement.empty _) = _
    rw [Mark.Tree.nodes_join]
    have hn : nodes Placement.empty = ∅ := by
      ext a
      simp only [Mark.Tree.mem_nodes,notMem_empty,iff_false]
      rintro ⟨k,_⟩
      exact Fin.elim0 k
    rw [hn,empty_union]
  exact (Initial.Place.nodes (-(r • embed z),tile F m 0) y.val).trans
    (congrArg (Finset.image (position F r z m)) he')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free
end
