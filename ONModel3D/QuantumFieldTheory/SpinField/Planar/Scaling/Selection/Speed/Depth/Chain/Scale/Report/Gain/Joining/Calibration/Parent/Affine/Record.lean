module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Index

/-! Identify a packet record with its letters on the true input support. -/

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

def decode (a : A) (v : Record A p B) (i : ↥(Register.support D ∪ B)) := lookup p a v i.val

def encode (w : ↥(Register.support D ∪ B) → A) : Record A p B :=
  (fun j x => w ⟨x.val,mem_union_left _ (mem_biUnion.mpr
    ⟨_,(p.enumerate j).property,x.property⟩)⟩,
   fun j => w ⟨_,mem_union_right _ (B.equivFin.symm j).property⟩)

include hd in
theorem decoded (v : Record A p B) : encode p (decode p a v) = v := by
  refine Prod.ext ?_ ?_
  · funext i x
    exact lookup_occupied p a v hd i x.property
  funext i
  exact (lookup_idle p a v (B.equivFin.symm i).property).trans
    (congrArg v.2 (B.equivFin.apply_symm_apply i))

include hd in
theorem encoded (w : ↥(Register.support D ∪ B) → A) : decode p a (encode p w) = w := by
  funext x
  rw [decode]
  rcases mem_union.mp x.property with hx|hx
  · obtain ⟨X,hX,hi⟩ := mem_biUnion.mp hx
    obtain ⟨i,hj⟩ := p.enumerate.surjective ⟨X,hX⟩
    have hj' : Cluster.site p i = X := congrArg Subtype.val hj
    rw [lookup_occupied p a _ hd i (show x.val ∈ Cluster.site p i by rwa [hj'])]
    rfl
  rw [lookup_idle p a _ hx]
  exact congrArg w (Subtype.ext (congrArg (fun i : ↥B => i.val) (B.equivFin.symm_apply_apply ⟨x.val,hx⟩)))

def letters (hd : Disjoint (Register.support D) B) (a : A) :
    Record A p B ≃ (↥(Register.support D ∪ B) → A) where
  toFun := decode p a
  invFun := encode p
  left_inv := decoded p hd a
  right_inv := encoded p hd a

theorem all_sites (hD : Turn.Draw.carry f D = E) (hB : B.image f = B') :
    (Register.support D ∪ B).image f = Register.support E ∪ B' := by
  rw [image_union,support_image hD,hB]

def transfer (hd : Disjoint (Register.support D) B) (he : Disjoint (Register.support E) B')
    (a : A) (α : Equiv.Perm A) (hD : Turn.Draw.carry f D = E) (hB : B.image f = B') :
    Record A p B ≃ Record A q B' :=
  ((letters p hd a).trans (Equiv.arrowCongr (along (all_sites hD hB)) α)).trans
    (letters q he a).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
