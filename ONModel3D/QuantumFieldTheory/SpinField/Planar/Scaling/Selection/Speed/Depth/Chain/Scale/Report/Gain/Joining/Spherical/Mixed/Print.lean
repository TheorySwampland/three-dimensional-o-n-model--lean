module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Relation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Native
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Reverse
import Mathlib.Tactic.Linarith

/-! A leaf may have any source chart. Every nested projector in a
common chart is represented by its original center and spacing. -/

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

variable {g w F} {d : ℝ}
    (hc : g.Clearance (d/2) F.ratio.val w) (hg : g.Internal d F.ratio.val)
    (hd : 16*F.protect ≤ d) (h : Fit F) (hw : ‖w‖ = 1)
    (hp : g.Protected d F.ratio.val)
local notation "underAt" => Diagram.BranchInside F.protect F.ratio.val (p)

def Aligned (g : Graph) (w : Atlas.Space) (F : Frame κ) (j : Diagram.Chain (form (kinds (g.place w)))) :=
  ∀ i, Diagram.BranchInside F.protect F.ratio.val (Tree.data (g.place w)) (.inr i) (.inr j) → g.patch w i = g.patch w j

include hc hg hd h hw in
omit [Fintype κ] in
theorem printed_leg (j : Diagram.Chain (σ)) (i : Diagram.Leg (σ)) :
    g.printed w j (.inl i) = .inl (leg w (g.patch w j) ((p).1 i)) := by
  let a := g.index w (.inl i)
  have he : g.word.2 a = .inl ((g.initial w).1 i) := (g.native w (.inl i)).symm
  have hu := hc.allows hg (by linarith only [hd,h.protect]) F.ratio_ge a
  have hv := hu (g.word.2 a).center (by
    rw [sub_self,Mobius.Table.radius_zero]
    exact mul_nonneg (by norm_num) (Item.last_pos F.ratio_ge _).le)
  have hw' : .inl ((p).1 i) = item (g.pole a) w (g.word.2 a) := g.placed w (.inl i)
  rw [he] at hv hw'
  change item (g.pole a) _ (g.word.2 a) = _
  rw [he,Sum.inl.inj hw',transfer_leg (g.unit a) hw hv]
  rfl

omit [Fintype κ] in
theorem printed_chain (j i : Diagram.Chain (σ)) (he : g.patch w i = g.patch w j) :
    g.printed w j (.inr i) = Tree.item (g.initial w) (.inr i) := by
  rw [native]
  change item (g.patch w i) (g.patch w j) _ = _
  rw [he,item_self]

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
