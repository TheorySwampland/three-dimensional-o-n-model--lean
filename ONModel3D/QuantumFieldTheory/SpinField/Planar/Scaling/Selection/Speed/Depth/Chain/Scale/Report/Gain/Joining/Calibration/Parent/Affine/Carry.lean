module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Grid

/-! The underlying packet action is injective and commutes with sums over subsets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
open Finset Network Network.Flow Acceleration
open Turn.Draw (carry_cancel input_injective unmap)
open Register (Packet)
open Precision.Raise (Record lookup word lookup_idle lookup_occupied)
open Recovery.Letter.Restart.Symmetry (Group3 site digit site_add)
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Report (zone)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

open Turn.Draw (Mark Marked transport relabel output)
open Stress.Fixed.Construction.Mesh.Root
open Precision.Lift (marker)

variable {X Y Z : Finset Site} {D E V : Finset (Finset Site)} {g : Group3}
    {m : ℕ} {H : ℝ} {z : Site}

theorem subset {f : Equiv.Perm Site} : Turn.Draw.carry f D ⊆ Turn.Draw.carry f E ↔ D ⊆ E := by
  refine ⟨fun h => ?_,image_subset_image⟩
  intro X hX
  obtain ⟨Y,hY,he⟩ := mem_image.mp (h (Turn.Draw.carry_mem f hX))
  exact input_injective f he ▸ hY

theorem difference (f : Equiv.Perm Site) (D V : Finset (Finset Site)) :
    Turn.Draw.carry f D \ Turn.Draw.carry f V = Turn.Draw.carry f (D \ V) := by
  ext X
  constructor
  · intro h
    obtain ⟨hd,hv⟩ := mem_sdiff.mp h
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hd
    exact Turn.Draw.carry_mem f (mem_sdiff.mpr ⟨hY,fun h => hv (Turn.Draw.carry_mem f h)⟩)
  intro h
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp h
  obtain ⟨hd,hv⟩ := mem_sdiff.mp hY
  refine mem_sdiff.mpr ⟨Turn.Draw.carry_mem f hd,fun h => ?_⟩
  obtain ⟨Z,hZ,he⟩ := mem_image.mp h
  exact hv (input_injective f he ▸ hZ)

def subsets (f : Equiv.Perm Site) (D : Finset (Finset Site)) :
    ↥D.powerset ≃ ↥(Turn.Draw.carry f D).powerset where
  toFun V := ⟨Turn.Draw.carry f V.val,mem_powerset.mpr (subset.mpr (mem_powerset.mp V.property))⟩
  invFun V := ⟨Turn.Draw.carry f.symm V.val,mem_powerset.mpr (by
    simpa only [carry_cancel] using
      (subset (f := f.symm)).mpr (mem_powerset.mp V.property))⟩
  left_inv V := Subtype.ext (carry_cancel f V.val)
  right_inv V := Subtype.ext (carry_cancel f.symm V.val)

theorem carry_then (f k : Equiv.Perm Site) (D : Finset (Finset Site)) :
    Turn.Draw.carry k (Turn.Draw.carry f D) = Turn.Draw.carry (f.trans k) D := by
  unfold Turn.Draw.carry
  rw [image_image]
  exact image_congr fun X _ => image_image ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
