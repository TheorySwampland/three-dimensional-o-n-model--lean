module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Wrap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Enclosure
import Mathlib.Tactic.Linarith

/-! Open the unique inner packet of a plain exterior, retaining its actual marked state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Mark
open Mark.Book (sphere)
open Room
open scoped Classical Matrix

namespace Wall

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    {b : Book κ} {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
    {F : Frame κ} {N : Tuning κ} {Z : Family → J}
    {w v O : Family} {g : Sphere} (hf : Fit F) (h : b.Printed L D F Z)

omit [Fintype κ] in
theorem opening (hf : Fit F) (hc : ClearAt F O g) (hp : Plain O)
    (hl : ∀ i, LocalAt F.protect F.ratio.val g (v.2 i)) :
    Tree.Insertion F.protect F.ratio.val (Tree.nodes O) (Tree.nodes v) (fun _ => False) := by
  have ha (i) (hi : i ∈ Tree.nodes O) (j) (hj : j ∈ Tree.nodes v) :
      Apart F.protect F.ratio.val i j := by
    obtain ⟨x,hx⟩ := Tree.plain_nodes hp hi
    obtain ⟨a,rfl⟩ := Tree.mem_nodes.mp hi
    obtain ⟨d,rfl⟩ := Tree.mem_nodes.mp hj
    have hs := (hc.clear a).resolve_right (by
      rw [hx]
      exact (add_nonneg (Real.sqrt_nonneg _) g.2.property.le).not_gt)
    have ht := hl d
    unfold LocalAt at ht
    unfold Apart
    linarith only [hs,ht,triangle (O.2 a).center (v.2 d).center g.1]
  exact ⟨Finset.disjoint_left.mpr fun i hi hj =>
      Tree.free_irrefl hf.one F.ratio_ge i (.inl (ha i hi i hj)),
    fun i hi j hj => Tree.exclusion hf.one F.ratio_ge (ha i hi j hj),
    fun i hi j _ => iff_false_intro (Tree.no_inside hf.one F.ratio_ge hp j i hi)⟩

include hf h in
theorem pair (hc : ClearAt F O g) (hp : Plain O)
    (hl : ∀ i, LocalAt F.protect F.ratio.val g (v.2 i))
    (hv : Proper F v) (hw : Proper F w)
    (he : Tree.nodes w = Tree.nodes O ∪ Tree.nodes v) :
    Z w = L (Mark.word J O * b.state L D F v) := by
  rw [b.state_eq L D h hw.legal hw.tuned]
  have hw' := b.evaluates L D hf hw.legal
  rw [he] at hw'
  have he' := (opening hf hc hp hl).graft hf.one F.ratio_ge hw'
    (b.evaluates L D hf hv.legal)
  have hi := (b.evaluates L D hf hc.legal).clear (C := fun _ => False)
    (fun _ _ => id) (b.state L D F v)
  rw [he'.unique hi hf.one F.ratio_ge,b.plain L D hf hc.legal hp]

variable (b L D)

include hf in
theorem wrap (e : Enclosure F w g) (n : ℕ) :
    b.state L D F (join w (ring g n)) =
      b.packet L D F.ratio g (b.state L D F w) n := by
  have hw := b.evaluates L D hf e.proper.legal
  have hv := b.evaluates L D hf (e.wrap n).legal
  rw [Tree.nodes_join,Finset.union_comm] at hv
  cases n with
  | zero =>
    rw [Tree.nodes_ring_zero,Finset.empty_union] at hv
    exact hv.unique hw hf.one F.ratio_ge
  | succ n =>
    rw [Tree.nodes_ring_succ] at hv
    refine Tree.wrapped hf.one F.ratio_ge ?_ hw hv
    intro i hi
    obtain ⟨a,rfl⟩ := Tree.mem_nodes.mp hi
    exact e.inside a

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
