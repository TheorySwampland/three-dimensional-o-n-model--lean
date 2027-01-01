module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free.Atoms

/-! Dilating the full ordinary block agrees node for node with
the registered graph assembled at its physical position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free

open Network Network.Flow Acceleration Function Finset
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid)
open Report (tile zone)
open Slot (Local)
open Cluster (Scheme)
open Mark.Tree (nodes)
open Initial.Place (act)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ t : ℝ} {m n : ℕ}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)
    (z : Site) (S : Finset (Grid m))

theorem idle_nodes (x : ↥S → Local F u) (a : Item) :
    a ∈ (nodes (idle g l z S (x ∘ index z S)).val).image (position F r z m) ↔
      ∃ j : ↥S, a ∈ ((nodes (x j).val).image
        (act (Report.center j.val,tile F m 0))).image (Item.scale l.down.factor) := by
  have he (k) (b : Item) :
      position F r z m
        (act ((Precision.Raise.ordinary g l.small l.lattice (grid z S)).center k,
              (Precision.Raise.ordinary g l.small l.lattice (grid z S)).scale k) b) =
      Item.scale l.down.factor (act (Report.center (index z S k).val,tile F m 0) b) := by
    have hs : (⟨r,g.geometry.step⟩ : Critical.Spacing) = l.down.factor :=
      Subtype.ext l.spacing
    change position F r z m (act (r • embed ((grid z S).equivFin.symm k).val,⟨r,_⟩) b) = _
    rw [← index_eq,hs,idle_position]
  rw [idle]
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨k,hk⟩ := (Turn.assembled _ _ _).mp hv
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hk
    refine ⟨index z S k,?_⟩
    rw [he]
    exact mem_image_of_mem _ (mem_image_of_mem _ hb)
  rintro ⟨j,h⟩
  obtain ⟨k,rfl⟩ := (index z S).surjective j
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
  rw [← he]
  exact mem_image_of_mem _ ((Turn.assembled _ _ _).mpr ⟨k,mem_image_of_mem _ hb⟩)

theorem joined (b : Gap.Physical.Block F m u t) (x : ↥(zone m t) → Local F u) :
    nodes (Bundle.recenter z (atom g l z (zone m t) (x ∘ index z (zone m t)))).val =
      nodes (l.down.atom (b.placed x)).val := by
  rw [atom_nodes]
  change _ = nodes (Slot.shrinkBy l.down.factor (b.placed x).val)
  rw [Mark.Tree.nodes_scale]
  ext a
  rw [idle_nodes]
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨v,hv,he⟩ := mem_image.mp hj
    exact mem_image.mpr ⟨v,(b.nodes_placed x v).mpr ⟨j,hv⟩,he⟩
  intro h
  obtain ⟨v,hv,he⟩ := mem_image.mp h
  obtain ⟨j,hj⟩ := (b.nodes_placed x v).mp hv
  exact ⟨j,mem_image.mpr ⟨v,hj,he⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free
end
