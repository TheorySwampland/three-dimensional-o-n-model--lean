module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Solve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Matrix

/-! Replace one analytic family of bounded operators on the full sequence by its physical sum, and only then apply it to the original measured column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant

open scoped Topology

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {X G U V E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {p : Family ℕ X V} {o : V}
    {A : V → E →L[ℝ] X →L[ℝ] U} {Q : V → (X →L[ℝ] G) →L[ℝ] E} {F : V → G →L[ℝ] U}
    {a : Family ℕ X (E →L[ℝ] X →L[ℝ] U)}
    {q : Family ℕ X ((X →L[ℝ] G) →L[ℝ] E)}
    {t : Family ℕ X (G →L[ℝ] U)}
    {S : Family ℕ X E} {R : Family ℕ X (X →L[ℝ] G)}

private theorem read_action :
    Close l w (Series.apply (Move.read (ContinuousLinearMap.compL ℝ X G U) t) R) (t ⋄ R) := by
  refine Close.of_diag fun s n x => ?_
  rw [Series.apply,Series.diag,Series.chain,Series.diag]
  rfl

theorem synthesis (hw : PositiveScale l w)
    (hp : BoundedCoeff l p) (ho : Tendsto (fun s => origin (p s)) l (𝓝 o))
    (ha : Evaluates l w p A a) (hq : Evaluates l w p Q q)
    (ht : Evaluates l w p F t) (hR : BoundedCoeff l R)
    (he : ∀ᶠ z in 𝓝 o, (A z).comp (Q z) = ContinuousLinearMap.compL ℝ X G U (F z))
    (hm : Modulo l w v S (Series.apply q R)) :
    Modulo l w v (Series.apply a S) (t ⋄ R) := by
  have hi := image (Y := (X →L[ℝ] G) →L[ℝ] X →L[ℝ] U)
    (ContinuousLinearMap.compL ℝ X G U) ht
  have hc := (ha.compose hq hw.zero).close hi hp ho hw he
  have h := hc.left (ContinuousLinearMap.id ℝ ((X →L[ℝ] G) →L[ℝ] X →L[ℝ] U)) hR
  have hl := hm.right (ContinuousLinearMap.id ℝ (E →L[ℝ] X →L[ℝ] U)) ha.bounded
  have hr := read_action (l := l) (w := w) (t := t) (R := R)
  have hz := (chain_apply (l := l) (w := w) a q R).symm
  exact hl.trans ((hz.trans (h.trans hr)).modulo v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve
end
