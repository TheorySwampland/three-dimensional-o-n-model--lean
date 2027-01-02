module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Compensation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Gram.Source

/-! Both directed shell equations use their true compensated ladder and the same motion of the measured template table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

open Filter Finset Meet Network Selection.Path Selection.Path.Series
open Network.Flow (Frame Wide Tuning)
open Meet.Resolvent (Sequence)
open PowerSeries (C)
open Network.Flow.Joint.Density (bridgeMatrix)
open WordJet (Direction)
open scoped Classical Topology Matrix

variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {q : Family ℕ X (Table.Map F.Tone)}
    {l : Filter ℕ} {w J : ℕ → ℝ} {o : F.Tables}

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {v : Family ℕ X X} {N : Tuning κ} {out : Bool}
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {V : Flow.Family → ℝ} (H : F.Solvable ι N r o V) (u : Wide)

open Move
variable {d : ℕ → X}
    (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hfit : Flow.Fit F) (hF : F.Paid N F.bound)
    (hm : ∀ k, Lag.Clock.Motion l w J k R d v) (hf : Period.Forward l w J R v)
    (hp : BoundedCoeff l q) (ht : Translates l w d q (fun s => q (s+1)))
    (ho : Tendsto (fun s => origin (q s)) l (𝓝 (F.slice o u.width)))

include hw hJ hfit hF hm hf hp ht ho

theorem inner : Line.Record l w v q
    (fun z => Boundary.slice _ u ((Boundary.ladder H H.climb rfl).map (F.put o u.width z)))
    (inward o u R q N) :=
  inward_record H hw hfit hF hp ho (Line.words o u hm hf hp ht)
    (Shift.Gram.source H u hw hJ hF hm hf hp ht ho)
    (climb H u (N.soft + F.octave F.ends.unit.val) hw hJ hm hf hp ht ho hF.long)

theorem outer : Line.Record l w v q
    (fun z => Boundary.slice _ u ((Boundary.ladder H (F.flat o) rfl).map (F.put o u.width z)))
    (outward o u R q N) :=
  outward_record H hw hfit hF hp ho (Line.words o u hm hf hp ht)
    (Shift.Gram.source H u hw hJ hF hm hf hp ht ho)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power
end
