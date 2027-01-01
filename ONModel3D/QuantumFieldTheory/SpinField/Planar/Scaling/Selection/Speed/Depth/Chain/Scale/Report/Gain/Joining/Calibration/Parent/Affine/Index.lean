module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Cell

/-! Transport the numerical enumerations and their underlying finite sets. -/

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

variable {H : ℝ} {X Y : Finset Site} {D E : Finset (Finset Site)}
    {f : Equiv.Perm Site}

def along (h : X.image f = Y) : ↥X ≃ ↥Y :=
  f.subtypeEquiv (by intro x; rw [← h]; simp)

def rank (h : X.image f = Y) : Fin X.card ≃ Fin Y.card :=
  (X.equivFin.symm.trans (along h)).trans Y.equivFin

theorem rank_eq (h : X.image f = Y) (j : Fin X.card) :
    (Y.equivFin.symm (rank h j)).val = f (X.equivFin.symm j).val := by
  rw [rank,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

def sets (h : Turn.Draw.carry f D = E) : ↥D ≃ ↥E :=
  Equiv.ofBijective (fun i => ⟨i.val.image f,h ▸ Turn.Draw.carry_mem f i.property⟩)
    ⟨fun _ _ hv => Subtype.ext (input_injective f (congrArg Subtype.val hv)),fun j => by
      obtain ⟨X,hX,hj⟩ := mem_image.mp (show j.val ∈ Turn.Draw.carry f D by rw [h]; exact j.property)
      exact ⟨⟨X,hX⟩,Subtype.ext hj⟩⟩

def order (p : Packet H D) (q : Packet H E) (h : Turn.Draw.carry f D = E) :
    Fin D.card ≃ Fin E.card :=
  (p.enumerate.trans (sets h)).trans q.enumerate.symm

theorem site_order (p : Packet H D) (q : Packet H E) (h : Turn.Draw.carry f D = E) (j : Fin D.card) :
    (Cluster.site p j).image f = Cluster.site q (order p q h j) := by
  rw [Cluster.site,Cluster.site,order,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem support_image (h : Turn.Draw.carry f D = E) : (Register.support D).image f = Register.support E := by
  subst E
  ext y
  rw [mem_image,Register.support,Register.support,mem_biUnion]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨X,hX,hx⟩ := mem_biUnion.mp hx
    exact ⟨_,Turn.Draw.carry_mem f hX,mem_image_of_mem _ hx⟩
  rintro ⟨Y,hY,hy⟩
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hY
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact ⟨x,mem_biUnion.mpr ⟨X,hX,hx⟩,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
