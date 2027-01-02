module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Evaluation

/-! A simultaneous identification near the reference can change the presentation of a static table without modifying the actual sampled coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide)
open WordJet (Direction)
open PowerSeries (coeff)
open scoped Topology Classical

variable {κ X P Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace P] [MeasurableSpace Q]
    {F : Frame κ} {l : Filter ℕ} {w : ℕ → ℝ}
    {v : Family ℕ X X} {q : Family ℕ X (Table.Map F.Tone)}
    {ρ σ : ℝ}

variable {K H : Table.Map F.Tone → Table.Map (P × ℕ)}
    {T U : Trace X P}

variable {z₀ : Table.Map F.Tone}

theorem local_evaluation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Table.Map F.Tone → E} {Z : Family ℕ X E}
    (h : Evaluates l w q U Z) (hw : PositiveScale l w)
    (hq : BoundedCoeff l q) (ho : Tendsto (fun s => origin (q s)) l (𝓝 z₀))
    (he : ∀ᶠ z in 𝓝 z₀, U z = V z) : Evaluates l w q V Z := by
  refine ⟨h.bounded,fun y hy => (h.value y hy).trans (Agree.eq fun m => ?_)⟩
  have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  exact (jet_limit (bounded_reindex hq ht) (ho.comp ht) (hy.trans_tendsto
    (hw.zero.comp ht)) m).eventually he

theorem Record.near (h : Record l w v q K T) (hw : PositiveScale l w)
    (hq : BoundedCoeff l q) (ho : Tendsto (fun s => origin (q s)) l (𝓝 z₀))
    (he : ∀ᶠ z in 𝓝 z₀, K z = H z) :
    Record l w v q H T := by
  intro ρ σ hρ hσ
  obtain ⟨A,Z,hA,hZ,hm,hr⟩ := h hρ hσ
  exact ⟨A,Z,hA,local_evaluation hZ hw hq ho (he.mono fun _ e => congrArg (lift P hρ hσ) e),
    hm,hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line
end
