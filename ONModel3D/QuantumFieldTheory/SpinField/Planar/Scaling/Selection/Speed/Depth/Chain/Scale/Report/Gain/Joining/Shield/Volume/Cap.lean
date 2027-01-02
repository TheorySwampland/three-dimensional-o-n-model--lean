module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Volume.Gap

/-! The finite cap has the same minimizer value after adjoining a remote component. No nonemptiness is required of the original graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Region

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Local (site region cap)
open Acceleration.Start.Transfer.Bulk (Size)
open Network.Volume (Space)
open Stress.Fixed.Construction.Mesh.Root (embed)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {u r b d K : ℝ} {X Y U : Finset Site}
    {w z v : Flow.Family} {i : Item} {y : Space}

theorem cap_lower {a : ℝ} (hb : a ≤ b)
    (h : ∀ i ∈ nodes w, a ≤ max (QFTInfra.Foundation.radius (WithLp.ofLp y-i.center)) i.first) :
    a ≤ cap b w y := by
  by_contra! he
  obtain ⟨i,hi⟩ := Local.cap_witness (he.trans_le hb)
  have hi' : max (QFTInfra.Foundation.radius (WithLp.ofLp y-(w.2 i).center))
      (w.2 i).first = cap b w y := by
    rw [← Volume.dist_center,Volume.center,WithLp.toLp_ofLp]
    exact hi
  exact he.not_ge ((h _ (mem_nodes.mpr ⟨i,rfl⟩)).trans_eq hi')

theorem cap_added (hf : Fit F) (hb : Size F u r b) (hv : Remote F u r X v)
    (hy : y ∈ region r X) (he : nodes z = nodes w ∪ nodes v) : cap b z y = cap b w y := by
  apply le_antisymm
  · refine cap_lower (Local.cap_le ..) fun i hi => ?_
    have hi' : i ∈ nodes z := he.symm ▸ mem_union_left _ hi
    obtain ⟨j,rfl⟩ := mem_nodes.mp hi'
    exact Transfer.Bulk.capped b j y
  refine cap_lower (Local.cap_le ..) fun i hi => ?_
  rw [he] at hi
  rcases mem_union.mp hi with hi|hi
  · obtain ⟨j,rfl⟩ := mem_nodes.mp hi
    exact Transfer.Bulk.capped b j y
  exact (Local.cap_le ..).trans ((far hf hb hv hy hi).1.le.trans (le_max_left ..))

theorem ball_added (hf : Fit F) (hb : Size F u r b) (hv : Remote F u r X v)
    (hy : y ∈ region r X) (he : nodes z = nodes w ∪ nodes v) (T : Tuning κ) :
    Transfer.Bulk.ball F T b z y = Transfer.Bulk.ball F T b w y := by
  rw [Transfer.Bulk.ball,Transfer.Bulk.ball,Local.tone,Local.tone,cap_added hf hb hv hy he]

theorem domain_iff (F : Frame κ) (T : Tuning κ) (w : Flow.Family) (y : Space) :
    (w,y) ∈ Transfer.Bulk.domain F T ↔
      ∀ i ∈ points w, F.pit T (i.center,i.scaleOf) ≤
        QFTInfra.Foundation.radius (WithLp.ofLp y-i.center) := by
  constructor
  · intro hh i hi
    obtain ⟨m,hm,rfl⟩ := leg_of_point hi
    exact hh.2 m hm
  intro h
  refine ⟨?_,fun m hm => h (Contact.leg w m) ?_⟩
  · change QFTInfra.Foundation.radius (WithLp.ofLp y - WithLp.ofLp y) <
      Frame.unit.2.val * F.period^T.hollow
    rw [Room.radial_zero]
    exact mul_pos Frame.unit.2.property (pow_pos F.period_pos _)
  exact mem_filter.mpr ⟨mem_nodes.mpr ⟨⟨m,hm.1⟩,(Room.slot_eq w ⟨m,hm.1⟩ 0).symm⟩,hm.2⟩

theorem domain_added (hf : Fit F) (hb : Size F u r b) (hv : Remote F u r X v)
    (hy : y ∈ region r X) (he : nodes z = nodes w ∪ nodes v) (T : Tuning κ) :
    (z,y) ∈ Transfer.Bulk.domain F T ↔ (w,y) ∈ Transfer.Bulk.domain F T := by
  rw [domain_iff,domain_iff,points,points,he,filter_union]
  refine ⟨fun h i hi => h i (mem_union_left _ hi),fun h i hi => ?_⟩
  rcases mem_union.mp hi with hi|hi
  · exact h _ hi
  exact (pit_le F T i).trans (far hf hb hv hy (mem_filter.mp hi).1).2.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Region
end
