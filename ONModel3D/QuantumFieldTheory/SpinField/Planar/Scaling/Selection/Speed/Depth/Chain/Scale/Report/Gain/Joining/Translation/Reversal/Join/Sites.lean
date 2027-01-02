module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cell.Share
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Placement

/-! Keep an explicit list of pending sites. The list fixes the insertion order and its support records exactly the sites still being accounted for. -/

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

def named (l : List ↥V) := l.toFinset.image Subtype.val

theorem mem_named (i : ↥V) (l : List ↥V) : i.val ∈ named l ↔ i ∈ l := by
  rw [named,mem_image]
  constructor
  · rintro ⟨j,hj,he⟩
    exact Subtype.ext he ▸ List.mem_toFinset.mp hj
  exact fun hi => ⟨i,List.mem_toFinset.mpr hi,rfl⟩

theorem named_sub (l : List ↥V) : named l ⊆ V := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  exact i.property

theorem named_cons (i : ↥V) (l : List ↥V) : named (i::l) = insert i.val (named l) := by
  rw [named,named,List.toFinset_cons,image_insert]

theorem named_nil : named ([] : List ↥V) = ∅ := by simp [named]

theorem fresh_named (h : (i::l).Nodup) : i.val ∉ named l :=
  mt (mem_named i l).mp (List.nodup_cons.mp h).1

theorem named_all (V : Finset Site) : named (univ : Finset ↥V).toList = V := by
  refine Subset.antisymm (named_sub _) fun i hi => ?_
  exact (mem_named ⟨i,hi⟩ _).mpr (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
