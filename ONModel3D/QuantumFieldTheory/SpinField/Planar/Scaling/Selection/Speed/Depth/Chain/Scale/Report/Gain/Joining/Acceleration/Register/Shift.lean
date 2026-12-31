module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Occupied
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Distant

/-! Translation through a whole parent period sends an anchor to
the translated anchor, and therefore sends each title to the
translated title. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}

abbrev shift (z : Site) (X : Finset Site) := StatisticalMechanics.move z X

theorem mem_shift : y ∈ shift z X ↔ ∃ x ∈ X, z+x = y := mem_map

theorem add_mem : z+x ∈ shift z X ↔ x ∈ X := StatisticalMechanics.mem_move z x

theorem shift_card (z : Site) (X : Finset Site) : (shift z X).card = X.card := card_map _

theorem shift_cancel (z : Site) (X : Finset Site) : shift (-z) (shift z X) = X := by
  ext x
  rw [← add_mem (z := z) (X := X),← add_mem (z := -z) (X := shift z X),neg_add_cancel_left]

theorem shift_injective (z : Site) : Function.Injective (shift z) :=
  Function.LeftInverse.injective (shift_cancel z)

theorem shift_union (z : Site) (X Y : Finset Site) :
    shift z (X ∪ Y) = shift z X ∪ shift z Y := by
  exact map_union X Y

theorem shift_nonempty (z : Site) (hx : X.Nonempty) : (shift z X).Nonempty := by
  obtain ⟨x,hx⟩ := hx
  exact ⟨_,add_mem.mpr hx⟩

theorem shifted (h : Connected H X) (z : Site) : Connected H (shift z X) := by
  refine ⟨shift_nonempty z h.1,fun U V hu hv he => ?_⟩
  have hh := congrArg (shift (-z)) he
  rw [shift_cancel,shift_union] at hh
  obtain ⟨i,hi,j,hj,hij⟩ := h.2 _ _ (shift_nonempty _ hu) (shift_nonempty _ hv) hh
  obtain ⟨a,ha,rfl⟩ := mem_shift.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_shift.mp hj
  rw [add_sub_add_left_eq_sub] at hij
  exact ⟨a,ha,b,hb,hij⟩

theorem connected_shift : Connected H (shift z X) ↔ Connected H X := by
  refine ⟨fun h => ?_,fun h => shifted h _⟩
  simpa only [shift_cancel] using shifted h (-z)

theorem anchor_shift (z : Site) (hX : X.Nonempty) : anchor (shift z X) = z + anchor X := by
  obtain ⟨x,hx,he⟩ := mem_shift.mp (anchor_mem (shift_nonempty z hX))
  have h₁ := anchor_min (add_mem.mpr (anchor_mem hX) : z+anchor X ∈ shift z X)
  rw [← he]
  apply toLex.injective
  refine le_antisymm (by rw [he]; exact h₁) ?_
  change toLex z + toLex (anchor X) ≤ toLex z + toLex x
  exact (add_le_add_iff_left _).mpr (anchor_min hx)

theorem parent_shift (m : ℕ) (z x : Site) :
    Block.index 0 m (width m • z + x) = z + Block.index 0 m x := by
  simpa only [Block.center,zero_add] using Carrier.Contact.index_shift m z x

theorem title_shift (m : ℕ) (z : Site) (hX : X.Nonempty) :
    title m (shift (width m • z) X) = shift z (title m X) := by
  rw [title,title,shift_card]
  split
  · rw [anchor_shift _ hX,parent_shift]
    simp [shift,StatisticalMechanics.move]
  ext y
  rw [mem_image,mem_shift]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨x,hx,rfl⟩ := mem_shift.mp ha
    exact ⟨_,mem_image_of_mem _ hx,(parent_shift _ _ _).symm⟩
  rintro ⟨a,ha,rfl⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  exact ⟨_,add_mem.mpr hx,parent_shift _ _ _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register
end
