module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Booking

/-! The graph-dependent booking is a measurable subset of the product of
the physical graph and the receiving sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical
open MeasureTheory Filter
open scoped Topology Classical

open Network Network.Flow
open Spherical.Mixed (Graph)
open Spherical.Pressure.Convolution (entry inventory reorder_of_inventory)


variable {I : Type} [LinearOrder I] [Countable I] [MeasurableSpace I]
    [MeasurableSingletonClass I] {s : I → Set Atlas.Space}
    {d : Item × Atlas.Space → Set Atlas.Space} {r : Item × Atlas.Space → ℝ}
    {c : Item × Atlas.Space → I}

theorem measurable_priority (hr : Measurable r) : Measurable (priority r) := by
  have he : MeasurableSet {q : Item × Atlas.Space | q.1.marks = 0} :=
    (measurableSet_singleton 0).preimage (Item.measurable_marks.comp measurable_fst)
  exact Measurable.ite he measurable_const (measurable_const.add hr.abs)

theorem booking_measurable (hs : Division s)
    (hd : MeasurableSet {z : (Item × Atlas.Space) × Atlas.Space | z.2 ∈ d z.1})
    (hr : Measurable r) (hc : Measurable c) (i : I) :
    MeasurableSet {z : Graph × Atlas.Space | z.2 ∈ booking s d r c z.1 i} := by
  apply graph_pred (P := fun g y => y ∈ booking s d r c g i)
  intro n
  let e : Graph.Input n × Atlas.Space → Fin n → Item × Atlas.Space :=
    fun z a => entry (Graph.assemble n z.1) a
  have he (a : Fin n) : Measurable fun z => e z a :=
    ((measurable_pi_apply a).comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_pi_apply a).comp (measurable_subtypeVal.comp (measurable_snd.comp measurable_fst)))
  exact measurable_reserve (Z := Graph.Input n × Atlas.Space) (A := Fin n) (s := s) (x := Prod.snd)
    (d := fun z a => d (e z a)) (r := fun z a => priority r (e z a)) (c := fun z a => c (e z a))
    (fun j => (hs.measurable j).preimage measurable_snd)
    (fun a => hd.preimage ((he a).prodMk measurable_snd))
    (fun a => (measurable_priority hr).comp (he a)) (fun a => hc.comp (he a)) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
