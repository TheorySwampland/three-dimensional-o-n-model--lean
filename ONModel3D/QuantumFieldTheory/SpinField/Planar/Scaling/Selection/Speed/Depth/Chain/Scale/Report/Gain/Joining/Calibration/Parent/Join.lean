module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Node

/-! The mixed packet and the dilated variation array have exactly
the same set of nodes in physical coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Network Network.Flow Acceleration Finset Function
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid)
open Report (tile zone)
open Slot (Local)
open Support (Fiber)
open Mark.Tree (nodes)
open Initial.Place (act)
open Gap.Broad (Buffer)
open Cluster (Scheme child child_output)
open Register (support)
open Precision.Raise (whole mix)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ t : ℝ} {n m : ℕ}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)
    (z : Site) (S : Finset (Grid m)) (i : Grid m)
    (w : Fiber F (r*(1/2+δ)) r {address z i})

def material (x : ↥S → Local F u) :=
  (whole g (packet g z i).1 (child_output z i).subset (covers z S i)).assemble
    (fun _ => mix g l.edge (disjoint z S i)
      (⟨w.val,w.property.enlarge le_rfl (occupied z i).symm.subset⟩,idleAtom g l z S i x))

theorem material_nodes (x : ↥S → Local F u) :
    nodes (Bundle.recenter z (material g l z S i w x)).val =
      (nodes w.val).image (position F r z m) ∪
      (nodes (idleAtom g l z S i x).val).image (position F r z m) := by
  let L := whole g (packet g z i).1 (child_output z i).subset (covers z S i)
  let y := mix g l.edge (disjoint z S i)
      (⟨w.val,w.property.enlarge le_rfl (occupied z i).symm.subset⟩,idleAtom g l z S i x)
  change nodes (Placement.translate (-(r • embed z)) (Placement.stack (L.family (fun _ => y)))) = _
  rw [Support.stack_one,Support.Layout.family,Support.translate_place]
  have he : L.scale 0 = tile F m 0 := Subtype.ext (Report.tile_zero (F := F) (m := m)).symm
  rw [he,show L.center 0 = 0 from rfl,zero_add]
  exact (Initial.Place.nodes (-(r • embed z),tile F m 0) y.val).trans
    (by change (nodes (Flow.join w.val _)).image _ = _; rw [Mark.Tree.nodes_join,image_union]; rfl)

local notation "Z" => zone m t

theorem joined (b : Buffer F m u (Length.width F δ) t) (hi : i ∈ zone m t)
    (x : ↥(zone m t) → Local F u) :
    nodes (Bundle.recenter z (material g l z (zone m t) i w x)).val =
      nodes (l.down.atom (b.placed i (update x ⟨i,hi⟩
        (l.up.atom (Bundle.recenter (address z i) w))))).val := by
  let P := update x ⟨i,hi⟩ (l.up.atom (Bundle.recenter (address z i) w))
  have hp : Buffer.allowed (v := Length.width F δ) i P := permitted l z Z i w hi x
  rw [material_nodes,active_nodes]
  change _ = nodes (Slot.shrinkBy l.down.factor (b.placed i P).val)
  rw [Mark.Tree.nodes_scale]
  ext a
  rw [mem_union,idle_nodes]
  have hh : a ∈ (nodes (b.placed i P).val).image (Item.scale l.down.factor) ↔
      ∃ j : ↥Z, a ∈ ((nodes (P j).val).image
        (act (Report.center j.val,Buffer.size (F := F) i j.val))).image (Item.scale l.down.factor) := by
    constructor
    · intro h
      obtain ⟨v,hv,he⟩ := mem_image.mp h
      obtain ⟨j,hj⟩ := (b.nodes_placed i P hp v).mp hv
      exact ⟨j,mem_image.mpr ⟨v,hj,he⟩⟩
    rintro ⟨j,hj⟩
    obtain ⟨v,hv,he⟩ := mem_image.mp hj
    exact mem_image.mpr ⟨v,(b.nodes_placed i P hp v).mpr ⟨j,hv⟩,he⟩
  rw [hh]
  constructor
  · rintro (ha|⟨j,hj,ha⟩)
    · refine ⟨⟨i,hi⟩,?_⟩
      simpa only [P,update_self,Buffer.size,ite_true] using ha
    have he : j ≠ ⟨i,hi⟩ := fun h => hj (congrArg Subtype.val h)
    exact ⟨j,by simpa only [P,update_of_ne he,Buffer.size,ite_eq_right hj] using ha⟩
  rintro ⟨j,hj⟩
  by_cases he : j.val = i
  · have h : j = ⟨i,hi⟩ := Subtype.ext he
    subst j
    exact Or.inl (by simpa only [P,update_self,Buffer.size,ite_true] using hj)
  have h : j ≠ ⟨i,hi⟩ := fun hh => he (congrArg Subtype.val hh)
  exact Or.inr ⟨j,he,by simpa only [P,update_of_ne h,Buffer.size,ite_eq_right he] using hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
