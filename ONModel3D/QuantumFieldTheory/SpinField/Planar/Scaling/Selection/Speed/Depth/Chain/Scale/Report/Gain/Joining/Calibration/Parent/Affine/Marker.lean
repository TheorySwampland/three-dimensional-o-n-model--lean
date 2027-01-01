module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Carry

/-! Vacant child sets are exactly the images of their parent marker sets. -/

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

theorem marker_image (m : ℕ) (g : Group3) (z x : Site) :
    (marker m x).image (fine m g z) = marker m (travel g z x) := by
  rw [marker,marker,image_singleton,Block.center,Block.center,zero_add,zero_add,
    fine,travel_apply,travel_apply,smul_add,Turn.Draw.site_nsmul]

theorem markers (m : ℕ) (g : Group3) (z : Site) (X : Finset Site) :
    Turn.Draw.carry (fine m g z) (X.image (marker m)) = (X.image (travel g z)).image (marker m) := by
  rw [Turn.Draw.carry,image_image,image_image]
  exact image_congr fun x _ => marker_image m g z x

theorem only (h : X.image (travel g z) = Y) :
    Turn.Draw.carry (fine m g z) D ⊆ Y.image (marker m) ↔ D ⊆ X.image (marker m) := by
  rw [← h,← markers,subset]

theorem unmarked (g : Group3) (z : Site) (h : D ⊆ X.image (marker m)) :
    (Register.output m D).image (travel g z) = Register.output m (Turn.Draw.carry (fine m g z) D) := by
  have he := (Precision.Lift.marked_only h).2
  conv => rhs; rw [← he,markers,Precision.Lift.marker_output]

theorem union_title (g : Group3) (z : Site) (m : ℕ) (w : Mark D) (h : V ⊆ D) :
    (V.biUnion (Turn.Draw.title m w)).image (travel g z) =
      (Turn.Draw.carry (fine m g z) V).biUnion (Turn.Draw.title m (transport (fine m g z) w)) := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨X,hX,hx⟩ := mem_biUnion.mp hx
    refine mem_biUnion.mpr ⟨_,Turn.Draw.carry_mem _ hX,?_⟩
    rw [Turn.Draw.title_image (project m g z) w (h hX)]
    exact mem_image_of_mem _ hx
  intro hy
  obtain ⟨Y,hY,hy⟩ := mem_biUnion.mp hy
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hY
  rw [Turn.Draw.title_image (project m g z) w (h hX)] at hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨x,mem_biUnion.mpr ⟨X,hX,hx⟩,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
