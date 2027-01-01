module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Marker

/-! The absent positions of a valid partial packet commute with the site action. -/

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

theorem disjoint (f : Equiv.Perm Site) :
    Disjoint (X.image f) (Y.image f) ↔ Disjoint X Y := by
  rw [disjoint_left,disjoint_left]
  refine ⟨fun h i hx hy => h (mem_image_of_mem _ hx) (mem_image_of_mem _ hy),?_⟩
  intro h i hx hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨k,hk,he⟩ := mem_image.mp hy
  exact h hj (f.injective he ▸ hk)

theorem vacancy (h : X.image (travel g z) = Y) (w : Mark D) :
    Precision.Circuit.Vacancy m Y (transport (fine m g z) w) (Turn.Draw.carry (fine m g z) V) ↔
      Precision.Circuit.Vacancy m X w V := by
  rw [Precision.Circuit.Vacancy,Precision.Circuit.Vacancy,difference,subset,only h]
  refine and_congr_right fun hv => and_congr_right fun hd => ?_
  rw [← unmarked g z hd,← union_title g z m w hv,disjoint]

theorem missing (g : Group3) (z : Site) {w : Mark D} (h : Precision.Circuit.Vacancy m X w V)
    (i : ↥(output m w)) :
    i ∈ Precision.Circuit.missing m w V ↔
      along (Turn.Draw.output_image (project m g z) w).symm i ∈
        Precision.Circuit.missing m (transport (fine m g z) w) (Turn.Draw.carry (fine m g z) V) := by
  rw [Precision.Circuit.missing,Precision.Circuit.missing,Precision.Raise.marked,Precision.Raise.marked,
    mem_filter,mem_filter,difference,← unmarked g z h.2.1]
  change _ ↔ _ ∧ travel g z i.val ∈ _
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
