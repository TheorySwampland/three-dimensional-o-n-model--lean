module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Gauge.Quotient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Track.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Gram

/-! A single displacement of a gauge pair, paid on the whole signed line. The two half-lines share one reference quotient and the same uniform constant limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gauge

open Filter Finset Network Meet Selection.Path Selection.Path.Series PowerSeries WordJet
open Network.Flow (Frame Wide Tuning)

open Reconcile.Projection (word_analytic)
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
    {q : Family ℕ X (Table.Map F.Tone)}
    {l : Filter ℕ} {w J : ℕ → ℝ} {B : ℝ}

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (H : F.Solvable ι N r o V) (u : Wide)

variable {v : Family ℕ X X} {d : ℕ → X}

include H in
theorem single (m : ℕ) (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hmove : ∀ k, Lag.Clock.Motion l w J k R d v) (hf : Period.Forward l w J R v)
    (hp : BoundedCoeff l q) (htp : Translates l w d q (fun s => q (s+1)))
    (ho : Tendsto (fun s => origin (q s)) l (𝓝 (F.slice o u.width)))
    (h₁ : V (F.gaugePair m 1) ≠ 0) :
    ∃ (D : ℤ → Family ℕ X ℝ) (P : Family ℕ X ℝ), BoundedCoeff l P ∧
      Evaluates l w q (fun z => Read.scalar o u (F.gaugePair m 0) z /
        Read.scalar o u (F.gaugePair m 1) z) P ∧
      Track.Paired l w v D (fun _ => P) ∧
      Tendsto (fun z : ℕ × ℤ => origin (D z.2 z.1)) (l ×ˢ ⊤)
        (𝓝 (V (F.gaugePair m 0) / V (F.gaugePair m 1))) ∧
      ∀ B : ℝ, ∀ᶠ s in l, ∀ n i, i ≤ n → ∀ x (a : ℤ), |(a:ℝ)| ≤ B*window w s →
        D a s i (fun _ => x) = coeff i (Ratio.factor o u R q s n x a m) := by
  have h := Track.state hmove hf hp htp ho
  obtain ⟨D,P,hD,hP,hA⟩ := Track.word (u := u) H.steady hw hJ h (F.gaugePair m 0)
  obtain ⟨D',P',hD',hP',hA'⟩ := Track.word (u := u) H.steady hw hJ h (F.gaugePair m 1)
  have hg : ContinuousAt (Read.scalar o u (F.gaugePair m 1)) (F.slice o u.width) :=
    (word_analytic o u _ _).continuousAt
  have he : Read.scalar o u (F.gaugePair m 1) (F.slice o u.width) = V (F.gaugePair m 1) := by
    rw [Read.scalar,F.put_slice,H.steady u]
  obtain ⟨U,b,hu,hb,ht⟩ := quotient hw hp ho hD hD' hP hP' hg he h₁
  refine ⟨U,b,hu.bounded,hb,hu.paired,hu.limit,fun B => ?_⟩
  filter_upwards [ht,hA B,hA' B] with s hs ha ha' n i hi x a ha₀
  exact hs a n x _ _ (fun j hj => ha n j hj x a ha₀) (fun j hj => ha' n j hj x a ha₀) i hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gauge
end
