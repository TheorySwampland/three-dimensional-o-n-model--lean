module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Record

/-! Compare the transformed record at an actual fine site, without a default-letter assumption. -/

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

variable {A : Type} {H : ℝ} {B B' : Finset Site} {D E : Finset (Finset Site)}
    {f : Equiv.Perm Site} (p : Packet H D) (q : Packet H E)
    (hd : Disjoint (Register.support D) B) (he : Disjoint (Register.support E) B')
    (a : A) (α : Equiv.Perm A) (hD : Turn.Draw.carry f D = E) (hB : B.image f = B')
    (v : Record A p B)

theorem at_site (x : Site) (hx : x ∈ Register.support D ∪ B) :
    lookup q a (transfer p q hd he a α hD hB v) (f x) = α (lookup p a v x) := by
  let e := along (all_sites hD hB)
  let x₀ : ↥(Register.support D ∪ B) := ⟨x,hx⟩
  change letters q he a (transfer p q hd he a α hD hB v) (e x₀) = α (letters p hd a v x₀)
  rw [transfer,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.trans_apply]
  exact congrArg (fun t => α (letters p hd a v t)) (e.symm_apply_apply x₀)

theorem at_idle (i : Fin B.card) :
    (transfer p q hd he a α hD hB v).2 (rank hB i) = α (v.2 i) := by
  have hx := (B.equivFin.symm i).property
  have hy := (B'.equivFin.symm (rank hB i)).property
  have h := at_site p q hd he a α hD hB v _ (mem_union_right _ hx)
  rw [← rank_eq hB,lookup_idle q a _ hy,lookup_idle p a _ hx,
    B.equivFin.apply_symm_apply,B'.equivFin.apply_symm_apply] at h
  exact h

theorem at_active (i : Fin D.card) (x : ↥(Cluster.site p i))
    (y : ↥(Cluster.site q (order p q hD i))) (hy : y.val = f x.val) :
    (transfer p q hd he a α hD hB v).1 (order p q hD i) y = α (v.1 i x) := by
  have hx : x.val ∈ Register.support D := mem_biUnion.mpr ⟨_,(p.enumerate i).property,x.property⟩
  have h := at_site p q hd he a α hD hB v _ (mem_union_left _ hx)
  rw [← hy,lookup_occupied q a _ he _ y.property,lookup_occupied p a _ hd i x.property] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
