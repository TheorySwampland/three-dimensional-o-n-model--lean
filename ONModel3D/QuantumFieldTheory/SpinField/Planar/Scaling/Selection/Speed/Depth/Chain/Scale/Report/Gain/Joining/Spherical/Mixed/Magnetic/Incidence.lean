module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Equivariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Independent

/-! The same labelled forest works on the two sheets. This
comparison uses the actual incidence table even at repeated centres. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Reflection

open Finset Network Network.Flow Network.Flow.Mark
open Calibration.Symmetry.Cube (spatial rotate Coherent)
open Critical (Spacing)
open Speed.Depth.Radial.Magnetic.Word
open scoped Classical

theorem shape (g : Graph) : kinds g.mirror.word = kinds g.word :=
  funext fun i => Graph.mirror_marks (g.word.2 i)

theorem index (g : Graph) (z : Atlas.Space) (i : Fin g.word.1) :
    (g.mirror.place (Atlas.flip z)).2 i = Graph.mirrorItem ((g.place z).2 i) :=
  placed (g.pole i) z (g.word.2 i)

theorem order (g : Graph) (z : Atlas.Space) (A B : ℝ) :
    Borel.order A B (draw (kinds g.word) (g.mirror.place (Atlas.flip z)).2) =
      Borel.order A B (draw (kinds g.word) (g.place z).2) := by
  have hm := (g.mirror.same_kinds (Atlas.flip z)).trans (shape g)
  funext i j
  have hw (x y : Item) : Within A B (Graph.mirrorItem x) (Graph.mirrorItem y) ↔ Within A B x y := by
    rw [← turn_item,← turn_item]
    exact Calibration.Symmetry.Cube.within _ _ _ _ _
  have he : Diagram.BranchInside A B (draw (kinds g.word) (g.mirror.place (Atlas.flip z)).2) i j ↔
      Diagram.BranchInside A B (draw (kinds g.word) (g.place z).2) i j := by
    erw [← Tree.item_within,← Tree.item_within,Graph.by_index _ hm,Graph.by_index _ hm,
      Graph.by_index _ (g.same_kinds z),Graph.by_index _ (g.same_kinds z),index,index]
    exact hw _ _
  simp only [Borel.order,he]

variable {κ : Type} [Fintype κ] {b : Book κ} {F : Frame κ}
  {L : Space ℝ →ₗ[ℝ] ℝ} {D : Module.End ℝ (κ → ℝ)}
  (he : F.ends = b.ends) (hc : Coherent b) (hD : ∀ y, gram F L (D y) = y)
  (hL : ∀ x, L (spatial axis x) = L x)
  {s : Diagram.Shape} {a a' p p' : Diagram.Data s}

include he hc hD hL in
set_option maxHeartbeats 1600000 in
theorem program (v : Diagram.Chain s → Atlas.Space) (z : Atlas.Space)
    (hl : ∀ i, spatial axis (token ℝ (p.1 i)) = token ℝ (p'.1 i))
    (hr : ∀ i, a'.2 i = rotate axis (a.2 i))
    (ho : Borel.order F.protect F.ratio.val p' = Borel.order F.protect F.ratio.val p) :
    spatial axis (Source.value L (token ℝ ∘ labels b F.ratio a p v z) (Book.key D)
      ((b.scheme s).program F.protect F.ratio.val p)) =
    Source.value L (token ℝ ∘ labels b F.ratio a' p' (Atlas.flip ∘ v) (Atlas.flip z)) (Book.key D)
      ((b.scheme s).program F.protect F.ratio.val p') := by
  let f := token ℝ ∘ labels b F.ratio a p v z
  let r := token ℝ ∘ labels b F.ratio a' p' (Atlas.flip ∘ v) (Atlas.flip z)
  let d := Book.key (s := s) D
  have h (n : ℕ) (i : Diagram.Branch s) :
      spatial axis (Source.value L f d ((b.scheme s).build F.protect F.ratio.val p n i)) =
      Source.value L r d ((b.scheme s).build F.protect F.ratio.val p n i) := by
    induction n generalizing i with
    | zero =>
      simp only [Cut.Scheme.build,Source.word,Multiset.map_zero,Multiset.prod_zero,map_one]
    | succ n ih =>
      cases i with
      | inl i =>
        simp only [Cut.Scheme.build,Cut.Scheme.step,Source.word,Multiset.map_singleton,
          Multiset.prod_singleton]
        exact hl i
      | inr i =>
        unfold f r d
        rw [Cut.Scheme.build,Cut.Scheme.step,wall,wall,chain_mirror he hc hD hL,
          Source.merge,Source.merge,map_prod,hr]
        exact congrArg (fun y => chain b L D F.ratio (Atlas.flip z) (Atlas.flip (v i))
          (rotate axis (a.2 i)) y _) (prod_congr rfl fun j _ => ih j)
  rw [Borel.invariant (b.scheme s) ho,Cut.Scheme.program,Source.merge,Source.merge,map_prod]
  exact prod_congr rfl fun i _ => h _ i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Reflection
end
