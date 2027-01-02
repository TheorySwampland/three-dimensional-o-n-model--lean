module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Definition

/-! The geometric and climbing terms share the same integer starting time and normalization. The latter takes one more genuine ratio. -/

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
open scoped Classical Topology

variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {q : Family ℕ X (Table.Map F.Tone)}
    {l : Filter ℕ} {w J : ℕ → ℝ} {o : F.Tables} {u : Wide}

def fill : Table.Map ℕ →L[ℝ] Table.Map (Unit × ℕ) :=
  Flow.pullback Prod.snd measurable_snd (fun _ => 1) measurable_const zero_le_one
    fun _ => (abs_one (α := ℝ)).le

def column (u : Wide) (S : F.Quantity o ℕ) (z : Table.Map F.Tone) : Table.Map (Unit × ℕ) :=
  fill (Boundary.slice ℕ u (S.map (F.put o u.width z)))

theorem column_apply (u : Wide) (S : F.Quantity o ℕ) (z : Table.Map F.Tone) (j : ℕ) :
    column u S z ((),j) = S.map (F.put o u.width z) (u,j) := by
  rw [column,fill,Flow.pullback_apply,one_mul,Boundary.slice_apply]

def trace (o : F.Tables) (u : Wide) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) (b : ℤ) (d : ℕ) : Line.Trace X Unit :=
  fun s n x a _ j => C ((F.ratio.val^j)⁻¹) *
    ∏ i ∈ range (j+d), Ratio.factor o u R q s n x (a-b-(i:ℤ)*F.long) F.long

theorem trace_apply (o : F.Tables) (u : Wide) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) (b : ℤ) (d s n : ℕ) (x : X) (a : ℤ) (j : ℕ) :
    trace o u R q b d s n x a () j = C ((F.ratio.val^j)⁻¹) *
      ∏ i ∈ range (j+d), Ratio.factor o u R q s n x (a-b-(i:ℤ)*F.long) F.long := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power
end
