module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Action

/-! Read the column at its signed insertion time. The derivative acts on the right and uses the same series as the substitution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase

open Filter Meet Network Selection.Path Selection.Path.Series
open Meet.Resolvent (Sequence)
open scoped Classical

variable {X : Type} {E Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (P : Family ℕ X (X →L[ℝ] Y))

def column (t : ℤ) : Family ℕ X (X →L[ℝ] Y) :=
  Lag.Clock.signed R P t ⋄ (fun s => (Lag.Ordinary.argument R s t).derivSeries)

theorem diagonal (t : ℤ) (s n : ℕ) (x y : X) :
    column R P t s n (fun _ => x) y =
      ∑ i ∈ Finset.range (n+1),
        (P (move t s)).comp (Lag.Ordinary.argument R s t) i (fun _ => x)
          ((Lag.Ordinary.argument R s t).derivSeries (n-i) (fun _ => x) y) := by
  rw [column,Series.chain,Series.diag,_root_.sum_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
