module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Action

/-! Sample the same moving table at a signed relative time. The polynomial is truncated only after substitution of the full trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock

open Meet Selection.Path Selection.Path.Series
open Meet.Resolvent (Sequence)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (p : Family ℕ X Y)

def signed (t : ℤ) : Family ℕ X Y :=
  fun s => (p (move t s)).comp (Ordinary.argument R s t)

def sample (s n : ℕ) (x : X) (t : ℤ) : Y :=
  (signed R p t s).partialSum (n+1) x

theorem signed_neg (i : ℕ) : signed R p (-(i:ℤ)) = Ordinary.action R p i := rfl

theorem signed_zero : signed R p 0 = p := Ordinary.action_zero R p

theorem sample_neg (s n : ℕ) (x : X) (i : ℕ) :
    sample R p s n x (-(i:ℤ)) = (Ordinary.action R p i s).partialSum (n+1) x := rfl

theorem sample_zero (s n : ℕ) (x : X) :
    sample R p s n x 0 = (p s).partialSum (n+1) x := by
  rw [sample,signed_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock
end
