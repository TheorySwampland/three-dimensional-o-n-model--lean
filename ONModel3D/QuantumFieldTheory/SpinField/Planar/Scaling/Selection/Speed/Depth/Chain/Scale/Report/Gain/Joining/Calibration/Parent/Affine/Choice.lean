module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Grid

/-! Both complete catalogues enumerate the same marked choices under the motion. -/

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

def choices {S S' : Finset (Finset Site)}
    (h : X.image (travel g z) = Y)
    (hs : Turn.Draw.Covers m H X S) (hs' : Turn.Draw.Covers m H Y S') :
    ↥(Turn.Draw.choices m H S X) ≃ ↥(Turn.Draw.choices m H S' Y) :=
  (Turn.Draw.«renaming» (fine m g z)).subtypeEquiv (by
    intro p
    change p ∈ Turn.Draw.choices m H S X ↔ relabel (fine m g z) p ∈ Turn.Draw.choices m H S' Y
    rw [Turn.Draw.mem_choices,Turn.Draw.mem_choices]
    change _ ↔ _ ∧ Turn.Draw.Cluster m H (transport (fine m g z) p.2) ∧
      output m (transport (fine m g z) p.2) = Y
    rw [cluster,Turn.Draw.output_image (project m g z),← h,(input_injective (travel g z)).eq_iff]
    refine ⟨fun h₁ => ⟨hs' _ ((cluster m g z p.2).mpr h₁.2.1) ?_,h₁.2⟩,
      fun h₁ => ⟨hs p h₁.2.1 h₁.2.2,h₁.2⟩⟩
    change output m (transport (fine m g z) p.2) = _
    rw [Turn.Draw.output_image (project m g z),h₁.2.2,h])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
