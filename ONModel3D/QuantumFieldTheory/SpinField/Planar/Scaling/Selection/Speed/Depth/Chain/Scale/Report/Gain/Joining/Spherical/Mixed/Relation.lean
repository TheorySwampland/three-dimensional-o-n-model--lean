module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Margin

/-! The ordinary forest below a cut has exactly the initial
parent relation in its own chart. -/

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

include hc hg hd h hw hp

set_option maxHeartbeats 900000 in
theorem copy (j : Diagram.Chain (σ)) :
    Interior.Copy F.protect F.ratio.val (p) (.inr j) (g.printed w j) := by
  constructor
  · intro x hx y hy hxy
    obtain ⟨a,rfl⟩ := g.found w F j x hx
    obtain ⟨b,rfl⟩ := g.found w F j y hy
    have hk := sub_legal hc hg hd h hw hp j
    unfold subgraph at hk
    rw [select_place] at hk
    have he : a = b := Tree.injective h.one F.ratio_ge hk hxy
    rw [he]
  intro x hx y hy
  obtain ⟨a,rfl⟩ := g.found w F j x hx
  obtain ⟨b,rfl⟩ := g.found w F j y hy
  rw [← Tree.item_within,placed,placed]
  have hs := (sub_protected hc hd h hw hp j).compare (i := a) (j := b)
    (hc.select (g.index w ∘ g.listing w F j)) (inside_clear hc hg hd h hw j) hd h.one F.ratio_ge hw (show ‖g.patch w j‖ = 1 from g.unit _)

  unfold subgraph at hs
  simp only [select_place] at hs
  exact hs

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
