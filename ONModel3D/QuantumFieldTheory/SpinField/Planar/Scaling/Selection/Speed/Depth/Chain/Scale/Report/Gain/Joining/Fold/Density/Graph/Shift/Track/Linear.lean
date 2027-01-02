module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Track.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Lift

/-! Linear readings and finite sums preserve the common base and both signed comparisons. The retention threshold may depend on the finitely many components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Lag
open Lag.Ordinary (Encodes Light)
open Period (Stacked Parallel)
open Resolve (Both branch pair pair_bound)
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {X E V F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k C : ℕ}
    {D H : ℤ → Family ℕ X E} {p : Family ℕ X E}

variable {o : E}

def many (L : E →L[ℝ] V) : Flow.Seq E →L[ℝ] Flow.Seq V :=
  Clock.lift (ContinuousLinearMap.id ℝ (E →L[ℝ] V)) L

private theorem on_line (L : E →L[ℝ] V) {A : Family ℕ X (Flow.Seq E)}
    {d : ℕ → Family ℕ X E} (h : Encodes k d A) :
    Encodes k (fun i => Move.read L (d i)) (Move.read (many L) A) := by
  intro s n x i
  change L (A s n x i) = _
  rw [h s n x i,map_smul]
  rfl

private theorem mapped (hw : PositiveScale l w) (L : E →L[ℝ] V)
    {d d' : ℕ → Family ℕ X E} (h : Parallel l w v d d') :
    Parallel l w v (fun i => Move.read L (d i)) (fun i => Move.read L (d' i)) := by
  intro k hk
  obtain ⟨A,A',ha,ha',hb,hb',hm⟩ := h k hk
  exact ⟨_,_,on_line L ha,on_line L ha',bounded_linear (many L) hb,
    bounded_linear (many L) hb',Move.read_modulo (many L) hw hm⟩

theorem Paired.read (h : Paired l w v D H) (hw : PositiveScale l w) (L : E →L[ℝ] V) :
    Paired l w v (fun j => Move.read L (D j)) (fun j => Move.read L (H j)) :=
  ⟨mapped hw L h.1,mapped hw L h.2⟩

theorem State.read (h : State l w v D p o) (hw : PositiveScale l w) (L : E →L[ℝ] V) :
    State l w v (fun j => Move.read L (D j)) (Move.read L p) (L o) := by
  refine ⟨h.paired.read hw L,?_,
    (L.continuous.tendsto o).comp h.limit,(L.continuous.tendsto o).comp h.base,
    bounded_linear L h.bounded⟩
  intro s
  obtain ⟨m,hm⟩ := h.tail s
  exact ⟨m,fun j hj => congrArg L.compFormalMultilinearSeries (hm j hj)⟩

theorem State.sum [CompleteSpace E] {I : Type} (hw : PositiveScale l w) (S : Finset I)
    {d : I → ℤ → Family ℕ X E} {q : I → Family ℕ X E} {b : I → E}
    (h : ∀ i ∈ S, State l w v (d i) (q i) (b i)) :
    State l w v (∑ i ∈ S, d i) (∑ i ∈ S, q i) (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [sum_empty]
    have hz : BoundedCoeff l (0 : Family ℕ X E) :=
      fun i => by
        simp only [Pi.zero_apply,FormalMultilinearSeries.zero_apply]
        exact isBigO_zero _ _
    exact State.fixed hw hz tendsto_const_nhds
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track
end
