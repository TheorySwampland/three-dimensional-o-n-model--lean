module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Ladder

/-! Place the bridge and its Gram inverse at the same physical sphere before restoring the compensation of the shell. -/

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
    {l : Filter ℕ} {w J : ℕ → ℝ} {o : F.Tables} {u : Wide}

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {v : Family ℕ X X} {N : Tuning κ} {out : Bool}

def rung (o : F.Tables) (u : Wide) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) (N : Tuning κ) (out : Bool) :
    Line.Trace X (κ × κ) :=
  fun s n x a p j =>
    let W := Read.word o u R q s n x (Line.start F N out a j)
    C (F.rung (j+1)) * (bridgeMatrix F W (j+1) * Arm.inverse (bridgeMatrix F W 0)) p.1 p.2

def inward (o : F.Tables) (u : Wide) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) (N : Tuning κ) : Line.Trace X (κ × κ) :=
  fun s n x a p j => rung o u R q N false s n x a p j *
    trace o u R q (N.soft + F.octave F.ends.unit.val) 1 s n x a () j

def outward (o : F.Tables) (u : Wide) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) (N : Tuning κ) : Line.Trace X (κ × κ) :=
  fun s n x a p j => rung o u R q N true s n x a p j * C ((F.ratio.val^j)⁻¹)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power
end
