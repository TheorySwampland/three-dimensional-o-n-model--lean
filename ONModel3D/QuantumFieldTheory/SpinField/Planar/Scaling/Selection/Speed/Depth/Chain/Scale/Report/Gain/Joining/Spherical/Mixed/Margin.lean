module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Prune
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Nested
import Mathlib.Tactic.Linarith

/-! The pole of an enclosing chain is a valid pole for the entire
interior. The estimate uses a direct comparison to that chain
regardless of the intervening depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
namespace Graph

variable {κ : Type} (g : Graph) (w : Atlas.Space) (F : Frame κ)
local notation "σ" => form (kinds (g.place w))
local notation "p" => Tree.data (g.place w)
local notation "insideAt" => Diagram.BranchInside F.protect F.ratio.val (p)

variable {g w F} {d : ℝ}
    (hc : g.Clearance (d/2) F.ratio.val w) (hg : g.Internal d F.ratio.val)
    (hd : 16*F.protect ≤ d) (h : Fit F) (hw : ‖w‖ = 1)
    (hp : g.Protected d F.ratio.val)

include hc hg hd h hw in
theorem inside_clear (j : Diagram.Chain (σ)) :
    (g.subgraph w F j).Clearance (d/2) F.ratio.val (g.patch w j) := by
  intro a
  let i := g.index w (g.listing w F j a)
  let k := g.index w (.inr j)
  have hu := (Tree.item_within _ _).mpr (g.lists w F j a)
  rw [placed,placed] at hu
  have hi : Within F.protect F.ratio.val ((g.place w).2 i) ((g.place w).2 k) := hu
  obtain ⟨h₁,h₂⟩ := nested hc hd h.protect F.ratio_ge hw hi
  have ht := dist_triangle (g.point k) (g.point i) (-g.pole k)
  rw [dist_comm (g.point k) (g.point i)] at ht
  have h₃ : 16 ≤ d := by linarith only [hd,h.protect]
  change d/2 * g.finalScale F.ratio.val i ≤ dist (g.point i) (-g.pole k)
  linarith only [h₁,ht,hg k,mul_le_mul_of_nonneg_right h₃
    (final_pos (g := g) F.ratio_ge k).le,mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ d)]

include hc hd h hw hp in
theorem sub_protected (j : Diagram.Chain (σ)) :
    (g.subgraph w F j).Protected d F.ratio.val :=
  hp.select (g.reindexing w F h (hp.legal hc hd h.one F.ratio_ge hw) j)

include hc hg hd h hw hp in
theorem sub_legal (j : Diagram.Chain (σ)) :
    Legal F.protect F.ratio.val ((g.subgraph w F j).place (g.patch w j)).2 :=
  (sub_protected hc hd h hw hp j).legal (inside_clear hc hg hd h hw j)
    hd h.one F.ratio_ge (g.unit _)

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
