module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Directed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Transfer

/-! The dual template row is read at the lower sphere of the bridge, including the extra step in an inward shell. -/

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
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {V : Flow.Family → ℝ} (H : F.Solvable ι N r o V)

def row (u : Wide) (k : κ) (z : Table.Map F.Tone) : Table.Map ((κ × κ) × ℕ) :=
  Flow.pullback (fun p : (κ × κ) × ℕ => (u,k,p.1.2)) .of_discrete
    (fun _ => 1) measurable_const zero_le_one (fun _ => (abs_one (α := ℝ)).le)
    (H.twin.map (F.put o u.width z))

theorem row_apply (u : Wide) (k : κ) (z : Table.Map F.Tone) (p : κ × κ) (j : ℕ) :
    row H u k z (p,j) = H.twin.map (F.put o u.width z) (u,k,p.2) := one_mul _

def gram (o : F.Tables) (u : Wide) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) (N : Tuning κ) (out : Bool) (k : κ) :
    Line.Trace X (κ × κ) :=
  fun s n x a p j =>
    Arm.inverse (bridgeMatrix F (Read.word o u R q s n x (Line.start F N out a j)) 0) k p.2

def Inverted (l : Filter ℕ) (w : ℕ → ℝ) (v : Family ℕ X X) (u : Wide)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (q : Family ℕ X (Table.Map F.Tone)) : Prop :=
  Line.Source l w v q (Prod.fst : ℤ × κ × κ → ℤ) (fun _ => 1)
    (fun z b => H.twin.map (F.put o u.width z) (u,b.2))
    (fun s n x b => Arm.inverse (bridgeMatrix F (Read.word o u R q s n x b.1) 0) b.2.1 b.2.2)

theorem read_gram (hw : PositiveScale l w) (h : Inverted H l w v u R q)
    (out : Bool) (k : κ) : Line.Record l w v q (row H u k) (gram o u R q N out k) := by
  intro ρ σ hρ hσ
  let f (p : Line.Index (κ × κ)) := (Line.start F N out p.1 p.2.2,k,p.2.1.2)
  have hm : ∀ z a p j, row H u k z (p,j) =
      (1:ℝ) * H.twin.map (F.put o u.width z) (u,(f (a,p,j)).2) := by
    intro z a p j
    rw [row_apply,one_mul]
  refine Line.Record.congr (Line.Source.transfer h hw (fun _ => one_pos) f (fun _ => 1)
    (Line.delay_start F N out) zero_le_one (fun _ => by rw [abs_one,mul_one])
    (row H u k) hm) (fun _ => rfl) ?_ hρ hσ
  intro s n x a p j
  simp only [map_one,one_mul,gram,f]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power
end
