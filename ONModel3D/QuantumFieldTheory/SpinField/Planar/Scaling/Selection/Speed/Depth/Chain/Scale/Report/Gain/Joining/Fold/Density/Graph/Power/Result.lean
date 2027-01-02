module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Formula
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Succ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Gauge.Result

/-! The two true products of moving ratios give the geometric and climbing columns on the same unaltered chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

open Filter Finset Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide Tuning)
open Meet.Resolvent (Sequence)
open PowerSeries (C)
open scoped Classical Topology

variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {q : Family ℕ X (Table.Map F.Tone)}
    {l : Filter ℕ} {w J : ℕ → ℝ} {o : F.Tables}

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {V : Flow.Family → ℝ}
    (H : F.Solvable ι N r o V) (u : Wide)

local notation "c₀" => F.slice o u.width

variable {v : Family ℕ X X} {d : ℕ → X} (b : ℤ)
    (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hmove : ∀ k, Lag.Clock.Motion l w J k R d v) (hf : Period.Forward l w J R v)
    (hp : BoundedCoeff l q) (htp : Translates l w d q (fun s => q (s+1)))
    (ho : Tendsto (fun s => origin (q s)) l (𝓝 (F.slice o u.width)))
    (hc : ∀ i : Fin 2, F.fee (F.gaugePair F.long i) ≤ F.bound)

include hw hJ hmove hf hp htp ho hc

theorem geometric :
    Line.Record l w v q (column u (F.geometric H.climb rfl)) (trace o u R q b 0) := by
  intro ρ σ hρ hσ
  obtain ⟨D,P,_,hP,hd,h₀,ht⟩ := Shift.Gauge.single H u F.long hw hJ hmove hf hp htp ho
    (denominator H hc)
  have hlim : Tendsto (fun z : ℕ × ℤ => origin (D z.2 z.1)) (l ×ˢ ⊤)
      (𝓝 (ratio o u c₀)) := by
    rw [ratio_base H u]
    exact h₀
  have hs := safe (inv_pos.mpr F.ratio.property).le (ratio_small H u hc) hlim b F.long
  have he : Compared l w v (steps b F.long D) P :=
    selection (D := D) (P := P) hw b F.long hd.1 hd.2
  exact he.record hw hp ho F.ratio.property hs (ratio_analytic H u hc) (ratio_small H u hc)
    (column_analytic u _) (geometric_column H u hc) hP
    (follow (D := D) (T := fun s n x a => Ratio.factor o u R q s n x a F.long) hw b F.long ht)
    hρ hσ

theorem climb :
    Line.Record l w v q (column u H.climb) (trace o u R q b 1) :=
  successor hw hp ho (geometric H u b hw hJ hmove hf hp htp ho hc) (next_column H u)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power
end
