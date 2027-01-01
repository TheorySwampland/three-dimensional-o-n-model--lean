module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Valid

/-! The action attached to a site in the common chart remembers the
native pole and all levels of the original mark. It is unchanged when
other components of the graph are pooled with it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch

open Finset Network Network.Flow Network.Flow.Mark
open Critical (Spacing)
open Mixed (Graph)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {M : Model F} {g f O : Graph}
    {U w : Atlas.Space} {t ρ α : Spacing} {K : ℝ} {n : ℕ}

namespace Cut

variable (b : Book κ) (L : Mark.Space ℝ →ₗ[ℝ] ℝ)
    (D : Module.End ℝ (κ → ℝ))

def action (F : Frame κ) (w u : Atlas.Space) : Item → Mark.Space ℝ → Mark.Space ℝ
  | .inl a, x => token ℝ (Mixed.leg u w a) * x
  | .inr q, x => Mixed.chain b L D F.ratio w u (q.1,q.2.1) x (q.2.2+1)

theorem label (hf : Fit F) (hw : Legal F.protect F.ratio.val (g.place w).2)
    (i : Fin g.word.1) (x : Mark.Space ℝ) :
    g.rewriteAt w b L D F ((g.place w).2 i) x =
      action b L D F w (g.pole i) (g.word.2 i) x := by
  obtain ⟨j,hj⟩ := Tree.owner_first (kinds (g.place w)) i
  have he : g.index w j = i := hj
  clear hj
  subst i
  rw [← g.placed w,Graph.rewriteAt,Mixed.rule,
    (Tree.item_injective hf.one F.ratio_ge hw).extend_apply,← g.native w]
  cases j with
  | inl i =>
    have hh := g.placed w (.inl i)
    change _ = Mixed.item (g.pole (g.index w (.inl i))) w (g.word.2 (g.index w (.inl i))) at hh
    rw [← g.native w (.inl i)] at hh
    simp only [Tree.item,Mixed.item,Sum.inl.injEq] at hh
    rw [Mixed.localRule,Tree.item,action,hh]
  | inr i => rfl

def Part (g f : Graph) :=
  ∀ i : Fin g.word.1, ∃ j : Fin f.word.1, g.word.2 i = f.word.2 j ∧ g.pole i = f.pole j

theorem part_rule (hf : Fit F) (hg : Legal F.protect F.ratio.val (g.place w).2)
    (hh : Legal F.protect F.ratio.val (f.place w).2) (he : Part g f) :
    Tree.Evaluates F.protect F.ratio.val (f.rewriteAt w b L D F)
      (Tree.nodes (g.place w)) (g.state w b L D F) := by
  refine (g.evaluates w b L D F hf hg).congr ?_
  intro a ha x
  obtain ⟨i,rfl⟩ := Tree.mem_nodes.mp ha
  obtain ⟨j,h₁,h₂⟩ := he i
  have hx : (g.place w).2 i = (f.place w).2 j := by
    simp only [Graph.place,h₁,h₂]
  refine (label b L D hf hg i x).trans ?_
  rw [hx]
  refine Eq.trans ?_ (label b L D hf hh j x).symm
  rw [h₁,h₂]

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch
end
