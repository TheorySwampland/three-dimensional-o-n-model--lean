module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Survey

/-! # Fixed labels for the refreshed table

A scalar expression on a specified finite set avoids transporting any
integrals along equalities of dependent index types. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

open Height.Distance
open NonGaussian

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ) (p : Part)

def fixedChange (ω : Sample) (k : Label) (S : Finset Label) (hk : k ∉ S) : ℝ :=
  let F (T : Finset Label) := fun u : ↥T × Fin 2 =>
    W.channel ν r N.k (N.length u.1.val.1) ω.1 (N.height ω u.1) (N.point ω u.1) none u.2
  let V (T : Finset Label) := fun (i : ↥T) (b : Posterior.Axis) (c : Fin 2) =>
    N.factor k i b • W.channel ν r N.k (N.length i.val.1) ω.1
      (N.height ω i) (N.point ω i) (some b) c
  let z := fun i : ↥S => (N.length k.1)⁻¹ • (N.point ω i - N.point ω k)
  let e := (Finset.subtypeInsertEquivOption hk).symm
  Chain.Table.affineCost z (polarization p) (Chain.Table.changeDistance ν r e
    (F (insert k S)) (V (insert k S)) (F S) (V S))

theorem affineChange_eq (ω : Sample) (k : Label) {S : Finset Label}
    (h : N.patch ω k = S) (hk : k ∉ S) :
    N.affineChange W ν r p ω k = N.fixedChange W ν r p ω k S hk := by
  subst S
  rfl

theorem affineChange_replaceHeight (a : Bool) (ω : Sample) (k : Label) (η : Height.Label) :
    N.affineChange W ν r p (replaceHeight a ω η) k =
      Chain.Table.affineCost (N.patchTable W ν r ω k).pos (polarization p)
        (distance ν r (N.insertEquiv ω k)
          (N.family W ν r ω k a (insert k (N.patch ω k)))
          (N.family W ν r ω k a (N.patch ω k)) (Height.level N.k N.D η)) := by
  rw [N.affineChange_eq W ν r p _ k (N.patch_replaceHeight a ω η k) (N.not_mem_patch ω k)]
  simp only [fixedChange,N.point_replaceHeight,N.height_replaceHeight,rotation_replaceHeight]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
