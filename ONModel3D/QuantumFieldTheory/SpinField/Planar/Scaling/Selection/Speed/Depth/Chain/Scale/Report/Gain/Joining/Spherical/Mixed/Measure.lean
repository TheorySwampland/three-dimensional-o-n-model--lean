module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Tangent

/-! On a common chart the placed family is measurable in both the
choice of chart and the original marked points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

variable {X : Type} [MeasurableSpace X] {z w : X → Atlas.Space} {x : X → Point 2}
    {i : X → Item}

set_option maxHeartbeats 1000000 in
theorem measurable_change (hz : Measurable z) (hw : Measurable w) (hx : Measurable x) :
    Measurable (fun a => Atlas.change (z a) (w a) (x a)) := by
  simpa only [Function.comp_def,Atlas.change] using
    Atlas.measurable_coord.comp (hw.prodMk (Atlas.measurable_chart.comp (hz.prodMk hx)))

theorem measurable_scale (hz : Measurable z) (hw : Measurable w) (hx : Measurable x) :
    Measurable (fun a => scale (z a) (w a) (x a)) := by
  have hm := Atlas.unit_smooth.continuous.measurable
  exact ((hm.comp hx).div (hm.comp (measurable_change hz hw hx))).subtype_mk

theorem measurable_item (hz : Measurable z) (hw : Measurable w) (hi : Measurable i) :
    Measurable (fun a => item (z a) (w a) (i a)) := by
  have hp := Item.measurable_pin.comp hi
  have hq := Item.measurable_marks.comp hi
  let R := fun a => scale (z a) (w a) (i a).pin.1 * (i a).pin.2.1
  let P := fun a => Atlas.change (z a) (w a) (i a).pin.1
  have hr : Measurable R :=
    (((measurable_subtypeVal.comp (measurable_scale hz hw hp.fst)).mul
      (measurable_subtypeVal.comp hp.snd.fst))).subtype_mk
  have hu : Measurable P := measurable_change hz hw hp.fst
  have hm : Measurable (fun a => (i a).marks - 1) :=
    (measurable_from_nat (f := fun n : ℕ => n-1)).comp hq
  have he (a) : item (z a) (w a) (i a) = if (i a).marks = 0 then
      Sum.inl (P a,R a,(i a).pin.2.2) else Sum.inr (P a,R a,(i a).marks-1) := by
    unfold P R
    cases i a <;> simp [item,leg,Item.marks,Item.pin]
  simp_rw [he]
  exact Measurable.ite (hq (measurableSet_singleton _))
    (measurable_inl.comp (hu.prodMk (hr.prodMk hp.snd.snd)))
    (measurable_inr.comp (hu.prodMk (hr.prodMk hm)))

theorem Graph.measurable_place (w : Atlas.Space) : Measurable (fun g : Graph => g.place w) := by
  apply Graph.measurable
  intro n
  have he (i : Fin n) : Measurable (fun x : (Fin n → Item) × Graph.Poles n =>
      item (x.2.val i) w (x.1 i)) :=
    measurable_item ((measurable_pi_apply i).comp (measurable_subtypeVal.comp measurable_snd))
      measurable_const ((measurable_pi_apply i).comp measurable_fst)
  exact (Network.Flow.measurable_mk n).comp (measurable_pi_iff.mpr he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
