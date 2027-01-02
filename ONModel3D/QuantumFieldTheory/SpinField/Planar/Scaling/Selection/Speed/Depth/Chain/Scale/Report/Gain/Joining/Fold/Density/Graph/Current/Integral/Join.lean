module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Integral.Sync
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Evaluation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Row

/-! Compose congruent families of bounded operators before taking a physical representative. This keeps a single error multiplier on the whole signed array. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Integral

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide Tuning Hulled)
open Resolve (Both branch)
open Real (exp log)


open scoped Topology Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1536
set_option maxRecDepth 5100
variable {X Y G V H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {ρ : ℝ} {P : Family ℕ X (G →L[ℝ] Y)}
    {D : ℤ → Family ℕ X (X →L[ℝ] Y)}
    {Z : ℤ → Family ℕ X (X →L[ℝ] G)}
    {A : Family ℕ X (Both (X →L[ℝ] G))}
    {S S' : Family ℕ X (Both (X →L[ℝ] Y))}

theorem compose_right {L L' : Family ℕ X (Y →L[ℝ] G)}
    {R : Family ℕ X V} {Q : Family ℕ X (V →L[ℝ] Y)} {B : Family ℕ X Y}
    (hL : Modulo l w v L L') (hL' : BoundedCoeff l L') (hB : BoundedCoeff l B)
    (h : Modulo l w v B (Series.apply Q R)) :
    Modulo l w v (Series.apply L B) (Series.apply (L' ⋄ Q) R) := by
  let I := ContinuousLinearMap.id ℝ (Y →L[ℝ] G)
  exact (hL.left I hB).trans ((h.right I hL').trans ((chain_apply L' Q R).symm.modulo v))

theorem join {L L' : Family ℕ X Y} {A : Family ℕ X G} {R : Family ℕ X V}
    {Q : Family ℕ X (V →L[ℝ] G)} {q : Family ℕ X H} {o : H}
    {f : H → Y} {T : H → V →L[ℝ] G} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : H → V →L[ℝ] E}
    (k : Y →L[ℝ] G →L[ℝ] E) (hw : PositiveScale l w)
    (hq : BoundedCoeff l q) (ho : Tendsto (fun t => origin (q t)) l (𝓝 o))
    (hL : Modulo l w v L L') (hf : Evaluates l w q f L')
    (hA : BoundedCoeff l A) (hR : Modulo l w v A (Series.apply Q R))
    (hQ : Evaluates l w q T Q) (he : ∀ᶠ z in 𝓝 o, (k (f z)).comp (T z) = U z) :
    ∃ Z, Evaluates l w q U Z ∧
      Modulo l w v (Series.apply (Move.read k L) A) (Series.apply Z R) := by
  have hK := Line.linear k hf
  have hM := Move.read_modulo (G := G →L[ℝ] E) k hw hL
  exact ⟨_,eval_congr hw.zero hq ho (hK.compose hQ hw.zero) he,
    compose_right hM hK.bounded hA hR⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Integral
end
