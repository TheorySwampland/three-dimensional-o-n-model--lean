module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Expand

/-! Take the first step of the discrete expansion on a root of
the physical graph. The standard term uses all the marks, and
each summand opens just one pair of projections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Speed.Depth.Radial.Magnetic.Word Network

namespace Graph

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (g : Graph) (w : Atlas.Space) (b : Book κ) (L : Space J →ₗ[J] J)
    (D : Module.End J (κ → J)) (F : Frame κ)
local notation "σ" => form (kinds (g.place w))
local notation "p" => Tree.data (g.place w)

def rootsAt := Diagram.Forest.roots F.protect F.ratio.val (p) univ

def exterior (i : Diagram.Branch (σ)) : Space J →ₗ[J] J :=
  let a := ∏ t ∈ (g.rootsAt w F).erase i, g.branch w b L D F t
  { toFun := fun y => L (y*a)
    map_add' := fun x y => by rw [add_mul,map_add]
    map_smul' := fun c y => by rw [smul_mul_assoc,map_smul,RingHom.id_apply] }

theorem at_root (i : Diagram.Branch (σ)) (hi : i ∈ g.rootsAt w F) :
    g.value w b L D F = g.exterior w b L D F i (g.branch w b L D F i) := by
  rw [value,original]
  exact congrArg L (mul_prod_erase _ _ hi).symm

variable {g w F} {d : ℝ}

theorem scalar (hc : g.Clearance (d/2) F.ratio.val w) (hg : g.Internal d F.ratio.val)
    (hd : 16*F.protect ≤ d) (h : Fit F) (hw : ‖w‖ = 1)
    (j : Diagram.Chain (σ)) (hj : Sum.inr j ∈ g.rootsAt w F) :
    let O := g.exterior w b L D F (.inr j)
    g.value w b L D F =
      g.outwardAt w b L D F j O +
        ∑ i ∈ range ((σ).2.2 j+1), g.splitAt w b L D F j O i :=
  (g.at_root w b L D F _ hj).trans (expand b L D hc hg hd h hw j _)

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
