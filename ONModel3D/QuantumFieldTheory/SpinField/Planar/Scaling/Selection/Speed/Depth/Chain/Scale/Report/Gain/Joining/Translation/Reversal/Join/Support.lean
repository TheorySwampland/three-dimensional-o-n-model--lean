module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Add

/-! The partial tuple is carried by exactly the permitted union. Every later step adds an available site before touching any unvisited neighbour. -/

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

theorem absent {i : ↥V} (hd : Disjoint Y (named (i::l))) (hn : (i::l).Nodup) :
    i.val ∉ Y ∪ named l := by
  rw [named_cons] at hd
  exact fun h => (mem_union.mp h).elim
    (fun hy => disjoint_left.mp hd hy (mem_insert_self ..)) (fresh_named hn)

theorem tail_disjoint {i : ↥V} (hd : Disjoint Y (named (i::l))) :
    Disjoint Y (named l) := hd.mono_right (by rw [named_cons]; exact subset_insert ..)

include hr hu hg hV hd hy hw in
theorem install_carrier (hn : l.Nodup) :
    Carrier F u r (Y ∪ named l) (install p x l).val := by
  induction l with
  | nil => simpa only [named_nil,union_empty,install] using hw
  | cons i l ih =>
    have hw' := ih (tail_disjoint hd) (List.nodup_cons.mp hn).2
    rw [install,named_cons,union_insert,
      add_exact p hr hu hg hV (union_site hV hy l) hw' (absent hd hn)]
    exact add_small p hr hu hg hw' (absent hd hn)

include hr hu hg hV hy hw in
theorem install_cons (hd : Disjoint Y (named (i::l))) (hn : (i::l).Nodup) :
    (install p x (i::l)).val = Flow.join (install p x l).val (p i).val :=
  add_exact p hr hu hg hV (union_site hV hy l)
    (install_carrier p hr hu hg hV (tail_disjoint hd) hy hw (List.nodup_cons.mp hn).2)
    (absent hd hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
