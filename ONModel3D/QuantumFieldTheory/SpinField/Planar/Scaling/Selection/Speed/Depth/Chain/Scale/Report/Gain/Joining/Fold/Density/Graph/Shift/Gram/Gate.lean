module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Gram.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Drive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Select

/-! A Gram matrix is a finite linear sum of the two-ended words. Read the entries on an entire copy of the signed axis by a bounded map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gram

open Filter Finset Network Meet Selection.Path Selection.Path.Series PowerSeries WordJet
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open Reconcile.Projection (rawGram raw_entry word_analytic gram_unit)
open Meet.Resolvent (Sequence)
open Move
open scoped Classical Topology _root_.Ring Matrix
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Family ℕ X (Table.Map F.Tone)}
    {l : Filter ℕ} {w J : ℕ → ℝ} {B : ℝ}

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {v : Family ℕ X X} {d : ℕ → X}

local notation "Op" => (κ → ℝ) →L[ℝ] κ → ℝ
local notation "Pair" => Fin F.ends.count × Fin F.ends.count

def gate (F : Frame κ) (b : Fin F.ends.count × Fin F.ends.count) : ℝ →L[ℝ] (Op) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (Flow.matrix
    (Flow.bounded (fun q : κ × κ => F.ends.left q.1 b.1 * F.ends.right q.2 b.2)))

theorem gate_entry (b : Pair) (c : ℝ) (i j : κ) :
    Flow.entry i j (gate F b c) = (F.ends.left i b.1 * F.ends.right j b.2) * c := by
  rw [gate,ContinuousLinearMap.smulRight_apply,map_smul,Flow.entry_matrix,Flow.bounded_finite,
    ContinuousLinearMap.id_apply,smul_eq_mul,mul_comm]

theorem gate_sum (F : Frame κ) (Y : Flow.Family → ℝ) :
    (∑ b : Fin F.ends.count × Fin F.ends.count, gate F b (Y (F.bridge b.1 b.2 0))) = rawGram F Y := by
  refine Flow.matrix_ext fun i j => ?_
  rw [map_sum,raw_entry,bridgeMatrix,Matrix.of_apply]
  exact Finset.sum_congr rfl fun b _ => gate_entry _ _ _ _

theorem eval_sum {I V Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {q : Family ℕ X V}
    {f : I → V → Y} {a : I → Family ℕ X Y} (hq : BoundedCoeff l q) (S : Finset I)
    (h : ∀ i ∈ S, Evaluates l w q (f i) (a i)) :
    Evaluates l w q (fun z => ∑ i ∈ S, f i z) (∑ i ∈ S, a i) := by
  induction S using Finset.induction with
  | empty =>
    simp only [sum_empty]
    have h₀ := Evaluates.linear (w := w) (0 : V →L[ℝ] Y) hq
    simpa only [sub_self] using eval_sub h₀ h₀
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

def entries (κ : Type) [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] :
    ((κ → ℝ) →L[ℝ] κ → ℝ) →L[ℝ] Table.Map (ℤ × κ × κ) :=
  (Flow.pullback Prod.snd measurable_snd (fun _ => 1) measurable_const zero_le_one
    (fun _ => (abs_one).le)).comp (Flow.collect fun p : κ × κ => Flow.entry p.1 p.2)

theorem entries_apply (L : Op) (b : ℤ × κ × κ) :
    entries κ L b = Flow.entry b.2.1 b.2.2 L := by
  rw [entries,ContinuousLinearMap.comp_apply,Flow.pullback_apply,Flow.collect_apply,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gram
end
