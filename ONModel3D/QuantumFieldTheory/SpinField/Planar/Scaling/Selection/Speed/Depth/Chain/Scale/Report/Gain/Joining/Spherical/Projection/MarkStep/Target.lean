module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Packed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Election
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Sample

/-! Exact step with an arbitrary remote measurement and any number of previous marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch

open Finset Network Network.Flow Network.Flow.Mark
open Critical (Spacing)
open Mixed (Graph)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {g f O : Graph}
    {U w : Atlas.Space} {t ρ α : Spacing} {K : ℝ} {n : ℕ}

namespace Cut


structure Setup (M : Model F) (K : ℝ) (t α ρ : Spacing) (n : ℕ) (U : Atlas.Space)
    (g O : Graph) : Prop where
  ready : Ready M K t
  eq : K = 4*M.radius
  geometry : Arm.Geometry M K
  scale : ρ.val = α.val*F.ratio.val^n
  short : ρ.val ≤ 1/4
  lattice : ∃ j : ℤ, ρ.val = F.period^j
  tiny : M.guard*ρ.val ≤ 1
  original : M.Valid (fun _ : Unit => U) (α.val/(K*F.ratio.val)) {()} g
  remote : Packed M O
  far : ∀ i, 8*M.guard*ρ.val + M.guard*O.finalScale F.ratio.val i < dist (O.point i) U

variable [Fintype κ] {b : Book κ} {o : F.Tables} {l : Grade.Gain F o}
    {η : Wide} {A C Δ : ℝ}

def Identity (p : Grade.Sample l b η C A Δ) (M : Model F) (z : Arm.Anchor U)
    (t α ρ : Spacing) (n : ℕ) (g O : Graph) : Prop :=
  let V := fun h : Graph => h.value (Graph.chosen M.guard F.ratio.val h) b p.L p.D F
  let Y := fun h : Graph => h.value z.pole b p.L p.D F
  let G := fun m => Arm.grow U z α m g
  V (union (G n) O) = V (union (G (n+1)) O) +
    ∑ i : κ, (p.D (fun k : κ => ∑ j, (F.ends.left k j * correction F t p.δ j) *
      Y (union (G n) (image z ρ t (F.ends.outer j))))) i *
      ∑ j, (F.ends.right i j * factor F t p.δ j) *
        V (union (image z ρ t (F.ends.inner j)) O)

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch
end
