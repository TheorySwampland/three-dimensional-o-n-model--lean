module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Match

/-! Identify the active nodes and the independent ordinary slots
before mixing them in the same graph. -/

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
open Cluster (Scheme)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ t : ℝ} {n m : ℕ}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)
    (z : Site) (S : Finset (Grid m)) (i : Grid m)
    (w : Fiber F (r*(1/2+δ)) r {address z i})


theorem active_nodes :
    (nodes w.val).image (position F r z m) =
      ((nodes (l.up.atom (Bundle.recenter (address z i) w)).val).image
        (act (Report.center i,tile F m 1))).image (Item.scale l.down.factor) := by
  change _ = ((nodes (Slot.shrinkBy l.up.factor
    (Placement.translate (-(r • embed (address z i))) w.val))).image _).image _
  rw [Mark.Tree.nodes_scale,Mark.Tree.nodes,Placement.translate,Mark.Tree.nodes]
  simp only [image_image]
  exact congrArg (univ.image ·) (funext fun j => active_position l z i (w.val.2 j))

theorem permitted (hi : i ∈ S) (x : ↥S → Local F u) :
    (∀ j : ↥S, Slot.ValidLocal F (Buffer.room (v := Length.width F δ) (u := u) i j.val)
      (update x ⟨i,hi⟩ (l.up.atom (Bundle.recenter (address z i) w)) j).val) := by
  intro j
  by_cases hj : j.val = i
  · have h : j = ⟨i,hi⟩ := Subtype.ext hj
    subst j
    rw [update_self,Buffer.room,ite_eq_left rfl]
    let Z : Zoom F (r*(1/2+δ)) (Length.width F δ) :=
      ⟨l.up.factor,l.up.period,l.room.le⟩
    exact Z.valid (Bundle.recenter _ w)
  rw [update_of_ne (show j ≠ ⟨i,hi⟩ from fun h => hj (congrArg Subtype.val h)),
    Buffer.room,ite_eq_right hj]
  exact (x j).property

def idleAtom (x : ↥S → Local F u) :=
  (Precision.Raise.ordinary g l.small l.lattice (free z S i)).assemble
    (fun k => Support.single r (x (digit z S i k)))

theorem idle_nodes (x : ↥S → Local F u) (a : Item) :
    a ∈ (nodes (idleAtom g l z S i x).val).image (position F r z m) ↔
      ∃ j : ↥S, j.val ≠ i ∧ a ∈ ((nodes (x j).val).image
        (act (Report.center j.val,tile F m 0))).image (Item.scale l.down.factor) := by
  have he (k) (b : Item) :
      position F r z m
        (act ((Precision.Raise.ordinary g l.small l.lattice (free z S i)).center k,
              (Precision.Raise.ordinary g l.small l.lattice (free z S i)).scale k) b) =
      Item.scale l.down.factor (act (Report.center (digit z S i k).val,tile F m 0) b) := by
    have hs : (⟨r,g.geometry.step⟩ : Critical.Spacing) = l.down.factor :=
      Subtype.ext l.spacing
    change position F r z m (act (r • embed ((free z S i).equivFin.symm k).val,⟨r,_⟩) b) = _
    rw [← digit_address,hs,idle_position]
  rw [idleAtom]
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨k,hk⟩ := (Turn.assembled _ _ _).mp hv
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hk
    refine ⟨digit z S i k,digit_ne z S i k,?_⟩
    rw [he]
    exact mem_image_of_mem _ (mem_image_of_mem _ hb)
  rintro ⟨j,hj,h⟩
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
  let k := number z S i j.val hj j.property
  have h₀ : digit z S i k = j := digit_number z S i _ hj _
  rw [← h₀,← he]
  refine mem_image_of_mem _ ((Turn.assembled _ _ _).mpr ⟨k,mem_image_of_mem _ ?_⟩)
  change b ∈ nodes (x (digit z S i k)).val
  rwa [h₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
