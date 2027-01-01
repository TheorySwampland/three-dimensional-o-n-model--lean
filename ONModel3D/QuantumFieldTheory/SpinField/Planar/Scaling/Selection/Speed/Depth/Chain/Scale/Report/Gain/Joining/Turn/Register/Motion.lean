module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Image

/-! The marked fiber is transported bijectively under any compatible
motion of the two grids preserving fine packets and coarse connectivity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration
open Acceleration.Register (Packet support size span region)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}

variable {p t : Marked}


variable {f g : Equiv.Perm Site}
    (he : ∀ x, Block.index 0 m (f x) = g (Block.index 0 m x))
    (hd : ∀ D, Packet H (carry f D) ↔ Packet H D)
    (hc : ∀ X : Finset Site, Connected H (X.image g) ↔ Connected H X)

include he hd hc

theorem relabel_mem (p : Marked) :
    relabel f p ∈ fiber m H (g y) n ↔ p ∈ fiber m H y n := by
  have hm : g y ∈ (output m p.2).image g ↔ y ∈ output m p.2 := by
    simp
  simp only [mem_fiber,relabel,Draw.Cluster,carry_size,hd,output_image he,hc,hm]

theorem fiber_image (y : Site) (n : ℕ) :
    fiber m H (g y) n = (fiber m H y n).image (relabel f) := by
  ext p
  rw [mem_image]
  constructor
  · intro hp
    refine ⟨relabel f.symm p,?_,relabel_cancel f.symm p⟩
    apply (relabel_mem he hd hc _).mp
    rw [show relabel f (relabel f.symm p) = p from relabel_cancel f.symm p]
    exact hp
  rintro ⟨t,ht,rfl⟩
  exact (relabel_mem he hd hc t).mpr ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
