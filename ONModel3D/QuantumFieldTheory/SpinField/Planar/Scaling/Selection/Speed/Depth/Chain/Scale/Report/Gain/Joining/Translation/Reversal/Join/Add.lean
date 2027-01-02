module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Sites

/-! Insert a passive letter at a previously free site. The actual support inclusion rules out clipping, even at adjacent cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Finset Network Network.Flow MeasureTheory
open Mark.Tree (nodes nodes_join mem_nodes)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Space Fiber Carrier unit)
open Acceleration.Start.Local (clip)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X V Y W : Finset Site}
    {a χ : Wide} {l : List ↥V} {i j : ↥V}
    (p : ∀ i : ↥V, Fiber F v r {i.val})
variable (hr : 0 < r) (hu : r/2 ≤ u) (hg : u+v < r)
    (hV : V ⊆ X) {x : Fiber F u r X} (hd : Disjoint Y (named l))
    (hy : Y ⊆ X) (hw : Carrier F u r Y x.val)

def addPoint (i : ↥V) (x : Fiber F u r X) : Fiber F u r X :=
  clip F u r X (Flow.join x.val (p i).val)

include hr hu hg hw in
theorem add_small (hi : i.val ∉ Y) :
    Carrier F u r (insert i.val Y) (Flow.join x.val (p i).val) :=
  Cell.together (Cell.partition hr hu hg hi (subset_insert ..) (mem_insert_self ..))
    hw (p i).property

include hr hu hg hV hy hw in
theorem add_exact (hi : i.val ∉ Y) :
    (addPoint p i x).val = Flow.join x.val (p i).val := by
  have h := (add_small p hr hu hg hw hi).enlarge le_rfl
    (insert_subset (hV i.property) hy)
  rw [addPoint,clip,dite_eq_left h]

def install (p : ∀ i : ↥V, Fiber F v r {i.val}) (x : Fiber F u r X) :
    List ↥V → Fiber F u r X
  | [] => x
  | i::l => addPoint p i (install p x l)

theorem union_site (hV : V ⊆ X) (hy : Y ⊆ X) (l : List ↥V) :
    Y ∪ named l ⊆ X := union_subset hy ((named_sub _).trans hV)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
