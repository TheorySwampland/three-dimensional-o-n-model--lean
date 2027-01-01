module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Lookup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Children
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Grid

/-! Affine transport respects the parent address and the ordinary zone. -/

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

variable {A : Type} {H t : ℝ} {Y Y' : Finset Site} {D E : Finset (Finset Site)}
    {m : ℕ} {g : Group3} {z : Site}

def fine (m : ℕ) (g : Group3) (z : Site) := travel g (width m • z)

theorem child (i : Grid m) (x : Site) :
    fine m g z (address x i) = address (travel g z x) (Recovery.Letter.Restart.Symmetry.digit g.1 m i) := by
  change width m • z + site g.1 (width m • x + i.val) =
    width m • (z + site g.1 x) + site g.1 i.val
  rw [site_add,Turn.Draw.site_nsmul g,smul_add,add_assoc]

theorem zone_card (hY : Y.image (travel g z) = Y') :
    (Y.biUnion fun y => (zone m t).image (address y)).image (fine m g z) =
      Y'.biUnion fun y => (zone m t).image (address y) := by
  subst Y'
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨w,hw,hx⟩ := mem_biUnion.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem (travel g z) hw,mem_image.mpr
      ⟨_,(Symmetry.Cube.zone_digit g m t i).mp hi,(child i w).symm⟩⟩
  intro hy
  obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨i,rfl⟩ := (Recovery.Letter.Restart.Symmetry.digit g.1 m).surjective j
  exact mem_image.mpr ⟨_,mem_biUnion.mpr ⟨w,hw,mem_image.mpr
    ⟨i,(Symmetry.Cube.zone_digit g m t i).mpr hj,rfl⟩⟩,child i w⟩

theorem shifted_children (hY : Y.image (travel g z) = Y')
    (hD : Turn.Draw.carry (fine m g z) D = E) :
    (Precision.Raise.children (zone m t) Y D).image (fine m g z) =
      Precision.Raise.children (zone m t) Y' E := by
  rw [Precision.Raise.children,Precision.Raise.children,image_sdiff _ _ (fine m g z).injective,
    zone_card hY,support_image hD]

theorem read (β : Group3 →* Equiv.Perm A) (a : A) (p : Packet H D) (q : Packet H E)
    (hY : Y.image (travel g z) = Y') (hD : Turn.Draw.carry (fine m g z) D = E)
    (v : Record A p (Precision.Raise.children (zone m t) Y D))
    {x : Site} (hx : x ∈ Y) (i : Grid m) (hi : i ∈ zone m t) :
    word q a (transfer p q (Precision.Raise.child_free _ _ _) (Precision.Raise.child_free _ _ _)
      a (β g) hD (shifted_children (t := t) hY hD) v)
        (travel g z x) (Recovery.Letter.Restart.Symmetry.digit g.1 m i) = β g (word p a v x i) := by
  have he : address x i ∈ Register.support D ∪ Precision.Raise.children (zone m t) Y D := by
    by_cases hu : address x i ∈ Register.support D
    · exact mem_union_left _ hu
    exact mem_union_right _ (Precision.Raise.child_used _ hx hi hu)
  exact (congrArg (lookup q a _) (child (g := g) (z := z) i x).symm).trans
    (at_site p q _ _ a (β g) hD _ v _ he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
