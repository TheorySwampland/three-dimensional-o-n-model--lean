module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Carry

/-! Successive transports preserve exactly the same selected fine representatives. -/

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

theorem relabel_then (f k : Equiv.Perm Site) (w : Mark D) :
    relabel k (relabel f ⟨D,w⟩) = relabel (f.trans k) ⟨D,w⟩ := by
  refine Turn.Draw.marked_eq (carry_then f k D) ?_
  intro Y hY
  change Y ∈ Turn.Draw.carry (f.trans k) D at hY
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hY
  change Turn.Draw.pick (transport k (transport f w)) _ = Turn.Draw.pick (transport (f.trans k) w) _
  rw [Turn.Draw.transported_pick _ _ hX,
    show X.image (f.trans k) = (X.image f).image k by rw [image_image]; rfl,
    Turn.Draw.transported_pick k _ (Turn.Draw.carry_mem f hX),Turn.Draw.transported_pick _ _ hX]
  rfl

theorem marked_slide (m : ℕ) (g : Group3) (z : Site) (w : Mark D) :
    relabel (fine m g z) ⟨D,w⟩ =
      ⟨Register.move m z (Turn.Draw.carry (site g.1) D),Turn.Draw.slide m z (transport (site g.1) w)⟩ := by
  rw [← Turn.Draw.relabel_slide]
  exact (relabel_then (site g.1) (Turn.Draw.translate m z) w).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
