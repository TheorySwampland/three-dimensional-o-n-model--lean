module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Pool

/-! The dynamic output solves a single recursion on placed items. Embedding the items in a larger graph preserves that recursion, including every level of the original marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch

open Finset Network Network.Flow Network.Flow.Mark
open Letter.Period.Magnetic.Insertion.Tree (Branch Wall Template)
open Spherical Spherical.Mixed
open Spherical.Mixed.Magnetic (Carries Compatible allowed)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

variable {κ J ι : Type} [CommRing J] {z w u : Atlas.Space}
    {x : Branch (Space J) ι} {a : J} {h t : Space J}
    {L H P : Space J →ₗ[J] J}

open Speed.Depth.Radial.Magnetic.Word
open Network.Flow.Room (markSet)
open Letter.Period.Magnetic.Insertion.Tree.Route (packet hit physical sample mark_injective)
variable [Fintype κ] [Algebra ℝ J] (b : Book κ) (D : Module.End J (κ → J))
    (C : Matrix κ κ J) (L H : Space J →ₗ[J] J) (F : Frame κ)

    (w Y : Atlas.Space) (g : Graph) (f : ℕ → ι)
    (hf : Fit F) (hg : Legal F.protect F.ratio.val (g.place w).2)

local notation "σ" => form (kinds (g.place w))
local notation "p₀" => Tree.data (g.place w)
local notation "r₀" => Graph.initial g w

local notation "X₀" => gather (markSet g.word) f (output b D C L H F g w Y)

include hf hg

theorem placed :
    Tree.Evaluates F.protect F.ratio.val (redraw b D C L H F w Y g f)
      (Tree.nodes (g.place w)) (X₀) := by
  rw [indexed_eq,← Tree.items_draw]
  refine evaluates b D C L H F (r₀) (p₀) (g.patch w) w
    (fun i => nativeSide (g.patch w i) Y F.ratio ((r₀).2 i))
    (fun i => slots f (g.index w (.inr i)).val)
    hf (Tree.item_injective hf.one F.ratio_ge hg) _ ?_ ?_
  · intro i
    rw [g.placed,rewrite_slot b D C L H F w Y g f hf hg,← g.native w]
    have hh := g.placed w (.inl i)
    change _ = Mixed.item (g.pole (g.index w (.inl i))) w (g.word.2 (g.index w (.inl i))) at hh
    rw [← g.native w (.inl i)] at hh
    simp only [Tree.item,Mixed.item,Sum.inl.injEq] at hh
    rw [Tree.item,site,hh,mul_one]
  intro i x
  rw [g.placed,rewrite_slot b D C L H F w Y g f hf hg,← g.native w]
  rfl

theorem included (G : Graph) (φ : ℕ → ι)
    (hG : Legal F.protect F.ratio.val (G.place w).2)
    (hi : ∀ i : Fin g.word.1, ∃ j : Fin G.word.1,
      g.word.2 i = G.word.2 j ∧ g.pole i = G.pole j ∧ slots f i.val = slots φ j.val) :
    Tree.Evaluates F.protect F.ratio.val (redraw b D C L H F w Y G φ)
      (Tree.nodes (g.place w)) (X₀) := by
  refine (placed b D C L H F w Y g f hf hg).congr ?_
  intro a ha x
  obtain ⟨i,rfl⟩ := Tree.mem_nodes.mp ha
  obtain ⟨j,h₁,h₂,h₃⟩ := hi i
  have hx : (g.place w).2 i = (G.place w).2 j := by
    simp only [Graph.place,h₁,h₂]
  erw [rewrite_slot b D C L H F w Y g f hf hg,hx,
    rewrite_slot b D C L H F w Y G φ hf hG,h₁,h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
