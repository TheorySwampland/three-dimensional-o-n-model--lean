module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Directed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Chart

/-! Select a fixed middle template in all bridges and recover the original matrix entry with its single rung compensation. -/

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

def left (o : F.Tables) (u : Wide) (hF : F.Paid N F.bound) (k : κ)
    (z : Table.Map F.Tone) : Table.Map ((κ × κ) × ℕ) :=
  Flow.pullback (fun p : (κ × κ) × ℕ => ((p.1.1,k),p.2)) .of_discrete
    (fun _ => 1) measurable_const zero_le_one (fun _ => (abs_one (α := ℝ)).le)
    (Line.block o u hF z)

theorem left_apply (o : F.Tables) (u : Wide) (hF : F.Paid N F.bound) (k : κ)
    (z : Table.Map F.Tone) (p : κ × κ) (j : ℕ) :
    left o u hF k z (p,j) = Line.block o u hF z ((p.1,k),j) := one_mul _

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem bridge_entry (o : F.Tables) (u : Wide)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (q : Family ℕ X (Table.Map F.Tone))
    (N : Tuning κ) (out : Bool) (s n : ℕ) (x : X) (a : ℤ) (i k : κ) (j : ℕ) :
    Line.bridge o u R q N out s n x a (i,k) j = C (F.rung (j+1)) *
      bridgeMatrix F (Read.word o u R q s n x (Line.start F N out a j)) (j+1) i k := by
  rw [Line.bridge,bridgeMatrix,Matrix.of_apply,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Line.scale,Line.chain,map_mul,mul_assoc,PowerSeries.smul_eq_C_mul]

theorem read_left (hw : PositiveScale l w) (h : Line.Words l w v o u R q)
    (hfit : Flow.Fit F) (hF : F.Paid N F.bound) (out : Bool) (k : κ) :
    Line.Record l w v q (left o u hF k) (fun s n x a p j =>
      Line.bridge o u R q N out s n x a (p.1,k) j) := by
  refine Line.Record.select (Line.Words.bridge h hw hfit hF out) hw
    (f := fun p : (κ × κ) × ℕ => (p.1.1,k)) .of_discrete _ ?_
  exact left_apply o u hF k

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {V : Flow.Family → ℝ} (H : F.Solvable ι N r o V)

def contract (u : Wide) (hF : F.Paid N F.bound) (z : Table.Map F.Tone) :=
  ∑ k, Flow.times (left o u hF k z) (row H u k z)

theorem contract_form (u : Wide) (hF : F.Paid N F.bound) :
    ∀ᶠ z in 𝓝 (F.slice o u.width), ∀ (p : κ × κ) (j : ℕ), contract H u hF z (p,j) =
      H.ladder.form (Flow.value F.cost F.period_pos (F.put o u.width z) u.width) (j,p) := by
  filter_upwards [(Flow.Slot.put_limit o u).eventually H.twin.eval] with z hz p j
  obtain ⟨i,t⟩ := p
  refine (map_sum (Table.eval ((i,t),j))
    (fun k => Flow.times (left o u hF k z) (row H u k z)) univ).trans ?_
  erw [Flow.Frame.rungs_form H.twin rfl]
  refine sum_congr rfl fun k _ => ?_
  have h := hz u (k,t)
  rw [show H.twin.weight = Flow.Weight.one from rfl,Flow.Weight.one_level,mul_one] at h
  have hb := (left_apply o u hF k z (i,t) j).trans
    (Line.block_apply hF o u z (i,k) j)
  have hm := Flow.Frame.ladders_form hF o
    (Flow.value F.cost F.period_pos (F.put o u.width z) u.width) (j+1) i k
  exact congrArg₂ (· * ·) (hb.trans hm.symm) ((row_apply H u k z (i,t) j).trans h)

theorem read_rung (hw : PositiveScale l w) (hfit : Flow.Fit F) (hF : F.Paid N F.bound)
    (h : Line.Words l w v o u R q) (hg : Inverted H l w v u R q) (out : Bool) :
    Line.Record l w v q (contract H u hF) (rung o u R q N out) := by
  intro ρ σ hρ hσ
  refine Line.Record.congr (Line.Record.sum univ
    (fun k z => Flow.times (left o u hF k z) (row H u k z))
    (fun k s n x a (p : κ × κ) j =>
      Line.bridge o u R q N out s n x a (p.1,k) j * gram o u R q N out k s n x a p j)
    (fun k _ => Line.Record.times (read_left hw h hfit hF out k)
      (read_gram H hw hg out k) hw)) (fun _ => rfl) ?_ hρ hσ
  intro s n x a p j
  simp only [rung,Matrix.mul_apply,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [bridge_entry,gram,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power
end
