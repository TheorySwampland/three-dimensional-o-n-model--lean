module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Away
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Advance

/-! Cut off a plane word only when a protected ball enters the deleted region. The test is measurable and respects the unordered list of magnetic items. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow MeasureTheory Critical Spherical
open QFTInfra.Foundation (Point)
open Mark.Tree (nodes mem_nodes nodes_join)
open Letter.Period.Magnetic.Placement (Layout stack place inside_place)
open Mixed (Graph)
open Projection.Registration (Model)
open Lens (View Away)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {u b B d : ℝ} {c : Point 2}
    {w z : Network.Flow.Family} {M : Projection.Registration.Model F}
    {r U : ℝ} {v : View F c r}

def Clear (G : Frame κ) (c : Point 2) (d : ℝ) (w : Network.Flow.Family) :=
  ∀ i, d + G.protect * (w.2 i).last G.ratio.val ≤ ‖(w.2 i).center - c‖

theorem measurable_clear : MeasurableSet {w | Clear G c d w} := by
  refine MeasurableSpace.measurableSet_iInf.mpr fun n => ?_
  change MeasurableSet {x : Fin n → Item |
    ∀ i, d + G.protect * (x i).last G.ratio.val ≤ ‖(x i).center - c‖}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le
    (measurable_const.add (((Item.measurable_last _).comp (measurable_pi_apply i)).const_mul _))
    (((Item.measurable_center.comp (measurable_pi_apply i)).sub measurable_const).norm)

theorem Clear.of_subset (h : Clear G c d z) (he : nodes w ⊆ nodes z) :
    Clear G c d w := by
  intro i
  obtain ⟨j,hj⟩ := mem_nodes.mp (he (mem_nodes.mpr (show ∃ j, w.2 j = w.2 i from ⟨i,rfl⟩)))
  rw [← hj]
  exact h j

theorem Clear.join (hw : Clear G c d w) (hz : Clear G c d z) :
    Clear G c d (Flow.join w z) := by
  intro i
  have hi : (Flow.join w z).2 i ∈ nodes (Flow.join w z) := mem_nodes.mpr ⟨i,rfl⟩
  rw [nodes_join,Finset.mem_union] at hi
  rcases hi with h|h
  · obtain ⟨j,hj⟩ := mem_nodes.mp h
    rw [← hj]
    exact hw j
  obtain ⟨j,hj⟩ := mem_nodes.mp h
  rw [← hj]
  exact hz j

theorem stack_clear {n : ℕ} {w : Fin n → Network.Flow.Family}
    (h : ∀ i, Clear G c d (w i)) : Clear G c d (stack w) := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    exact (h 0).join (ih (w := fun i => w i.succ) fun i => h i.succ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
