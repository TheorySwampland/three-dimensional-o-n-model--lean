module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Unweight.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Frame

/-! The number of marks survives reordering and a change of affine
frame, so the unweighted table identity also holds with compensation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Critical Network Network.Flow Network.Flow.Slot Finset
open Eliminate (low)
open Letter.Period.Magnetic.Initial
open Letter.Period.Magnetic
open scoped Classical

variable {κ : Type} {F : Frame κ} {v w : Family}

theorem marks_nodes (hf : Fit F) (h : Place.Valid F v) :
    count v.2 = ∑ i ∈ Mark.Tree.nodes v, i.marks := by
  rw [Mark.Tree.nodes,sum_image (Mark.Tree.injective hf.one F.ratio_ge h.1).injOn]
  rfl

theorem marks_motion (hf : Fit F) (q : Sphere)
    (hv : Place.Valid F v) (hw : Place.Valid F w)
    (he : (Mark.Tree.nodes v).image (Place.act q) = Mark.Tree.nodes w) :
    count v.2 = count w.2 := by
  rw [marks_nodes hf hv,marks_nodes hf hw,← he,sum_image (Place.injective q).injOn]
  exact sum_congr rfl fun i _ => by rw [Place.act,Letter.Period.Magnetic.Placement.marks_shift,Item.marks_scale]

namespace Supply

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η)
    {b : Mark.Book κ} {L : Mark.Space ℝ →ₗ[ℝ] ℝ} {D : Module.End ℝ (κ → ℝ)}

theorem invariant (hd : 3 ≤ d) (hs : Mark.Similar L)
    (hp : b.Printed L D X.F (value X.F.cost X.F.period_pos (X.plain hd) η.width)) :
    Place.Invariant X.F (value X.F.cost X.F.period_pos X.o η.width) := by
  intro q v w hv hw he
  rw [X.compare hd v,X.compare hd w,marks_motion X.valid.fit q hv hw he,
    Place.invariant X.valid.fit hs hp q v w hv hw he]

end Supply
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
