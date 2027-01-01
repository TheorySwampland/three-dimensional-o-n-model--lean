module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Branch

/-! On a legal word the local rule at a placed item depends only on
its native item and pole. Permuting these pairs preserves the state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Graph

open Finset Network Network.Flow Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open scoped Classical

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    {g h : Graph} {w : Atlas.Space}

def atItem (F : Frame κ) (w u : Atlas.Space) (x y : Item) (v : Space J) : Space J :=
  match x with
  | .inl _ => token J y.pin * v
  | .inr t => chain b L D F.ratio w u (t.1,t.2.1) v (t.2.2+1)

theorem rewriteAt_index (hf : Fit F) (hl : Legal F.protect F.ratio.val (g.place w).2)
    (i : Fin g.word.1) :
    g.rewriteAt w b L D F ((g.place w).2 i) =
      atItem b L D F w (g.pole i) (g.word.2 i) ((g.place w).2 i) := by
  obtain ⟨j,hj⟩ := Tree.owner_first (kinds (g.place w)) i
  have he : g.index w j = i := hj
  rw [← he,← g.native w j,← g.placed w j,rewriteAt,rule,
    (Tree.item_injective hf.one F.ratio_ge hl).extend_apply]
  cases j <;> rfl

variable (e : Fin g.word.1 ≃ Fin h.word.1) (hw : ∀ i, g.word.2 i = h.word.2 (e i))
    (hp : ∀ i, g.pole i = h.pole (e i))
include hw hp

theorem place_perm (w : Atlas.Space) (i : Fin g.word.1) :
    (g.place w).2 i = (h.place w).2 (e i) := by simp only [place,hw,hp]

theorem nodes_perm (w : Atlas.Space) :
    Tree.nodes (g.place w) = Tree.nodes (h.place w) := by
  ext x
  rw [Tree.mem_nodes,Tree.mem_nodes]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨e i,(place_perm e hw hp w i).symm⟩
  rintro ⟨j,rfl⟩
  obtain ⟨i,rfl⟩ := e.surjective j
  exact ⟨i,place_perm e hw hp w i⟩

theorem state_perm (hf : Fit F)
    (hg : Legal F.protect F.ratio.val (g.place w).2)
    (hh : Legal F.protect F.ratio.val (h.place w).2) :
    g.state w b L D F = h.state w b L D F := by
  have hs := h.evaluates w b L D F hf hh
  rw [← nodes_perm e hw hp w] at hs
  refine Tree.Evaluates.unique ((g.evaluates w b L D F hf hg).congr ?_) hs hf.one F.ratio_ge
  intro x hx v
  obtain ⟨i,rfl⟩ := Tree.mem_nodes.mp hx
  rw [rewriteAt_index b L D hf hg i,place_perm e hw hp w i,
    rewriteAt_index b L D hf hh (e i),hw i,hp i]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Graph
end
