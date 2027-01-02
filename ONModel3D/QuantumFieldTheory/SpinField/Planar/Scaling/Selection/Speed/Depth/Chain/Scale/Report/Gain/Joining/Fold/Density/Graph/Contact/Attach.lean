module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Clear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Wrap

/-! Open a local family with a chain around it. The reader is the very same exterior for every depth and for every choice of the family inside the bottom sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (packet erase)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)

open Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Reconcile.Dynamic (state rule evaluates)
open Room (ClearAt LocalAt Proper Enclosure)

variable [Fintype κ] (b : Book κ) (L : Space J →ₗ[J] J)
    (G : Sphere → Matrix κ κ J)
    {F} {O v w : Flow.Family} {g : Sphere} (hf : Fit F) (hc : ClearAt F O g)

include hf in
theorem wrap (h : Enclosure F v g) (n : ℕ) :
    state b L G F (join v (ring g n)) =
      packet b L G F.ratio g (state b L G F v) n := by
  have hv := evaluates b L G hf h.proper.legal
  have ha := evaluates b L G hf (h.wrap n).legal
  rw [nodes_join,Finset.union_comm] at ha
  cases n with
  | zero =>
    rw [Flow.Mark.Tree.nodes_ring_zero,Finset.empty_union] at ha
    exact ha.unique hv hf.one F.ratio_ge
  | succ n =>
    rw [Flow.Mark.Tree.nodes_ring_succ] at ha
    refine Flow.Mark.Tree.wrapped hf.one F.ratio_ge ?_ hv ha
    intro i hi
    obtain ⟨k,rfl⟩ := mem_nodes.mp hi
    exact h.inside k

theorem attach (n : ℕ)
    (he : Enclosure F v (F.sink n g)) (hw : Proper F w)
    (hs : w = join O (join (ring (F.sink n g) n) v)) :
    L (state b L G F w) =
      reader b L G hf hc (packet b L G F.ratio (F.sink n g) (state b L G F v) n) := by
  have hl (i) : LocalAt F.protect F.ratio.val g
      ((join v (ring (F.sink n g) n)).2 i) := by
    have ha := Room.line_in F.ratio_ge g n
    cases i using Fin.addCases with
    | left i =>
      simp only [join,Fin.append_left]
      exact lt_of_lt_of_le ((he.inside i).localAt (Room.of_fit hf)) ha.le
    | right i =>
      simp only [join,Fin.append_right]
      exact Room.ring_local (Room.of_fit hf) ha i
  rw [← wrap b L G hf he n]
  exact opened b L G hf hc hl (he.wrap n) hw
    (by rw [hs,nodes_join,nodes_join,nodes_join v,Finset.union_comm (nodes v)])

theorem attach_plain (n : ℕ)
    (he : Enclosure F v (F.sink n g)) (hp : Plain v) (hw : Proper F w)
    (hs : w = join O (join (ring (F.sink n g) n) v)) :
    L (state b L G F w) =
      reader b L G hf hc (packet b L G F.ratio (F.sink n g) (Flow.Mark.word J v) n) := by
  have hv := evaluates b L G hf he.proper.legal
  rw [attach b L G hf hc n he hw hs,hv.unique
    (Flow.Mark.Tree.evaluates_plain hf.one F.ratio_ge hp he.proper.legal
      (fun i => by rw [rule,mul_one])) hf.one F.ratio_ge]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end
