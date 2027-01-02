module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Tuple

/-! After forgetting only the order of the appended tuple, the complete physical input has exactly the same nodes as the canonical layout. -/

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

open Translation.Reversal.Monomial (join join_nodes Frozen)

def arrange (p : ∀ i : ↥V, Fiber F v r {i.val}) : Frozen F v r V :=
  fun i => p (V.equivFin.symm i)

include hr hu hg hV hd hy hw in
theorem install_nodes (hn : l.Nodup) :
    nodes (install p x l).val =
      nodes x.val ∪ l.toFinset.biUnion (fun i => nodes (p i).val) := by
  induction l with
  | nil => simp [install]
  | cons i l ih =>
    rw [install_cons p hr hu hg hV hy hw hd hn,nodes_join,
      ih (tail_disjoint hd) (List.nodup_cons.mp hn).2,List.toFinset_cons,biUnion_insert]
    rw [union_assoc,union_comm _ (nodes (p i).val)]

include hr hu hg hV hy hw in
theorem install_all (hd : Disjoint Y V) :
    nodes (install p x (univ : Finset ↥V).toList).val = nodes (Translation.Reversal.Monomial.join x.val (arrange p)) := by
  rw [install_nodes p hr hu hg hV (by rw [named_all]; exact hd) hy hw
    (Finset.nodup_toList _),Finset.toList_toFinset,join_nodes]
  refine congrArg (nodes x.val ∪ ·) ?_
  ext j
  simp only [mem_biUnion,mem_univ,true_and,arrange]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨V.equivFin i,?_⟩
    exact (congrArg (fun k : ↥V => nodes (p k).val)
      (V.equivFin.symm_apply_apply i)).symm ▸ hi
  rintro ⟨i,hi⟩
  exact ⟨_,hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
