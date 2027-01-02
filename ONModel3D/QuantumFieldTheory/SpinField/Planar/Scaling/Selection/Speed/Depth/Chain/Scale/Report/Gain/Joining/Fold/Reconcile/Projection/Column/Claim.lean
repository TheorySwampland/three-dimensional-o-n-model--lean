module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Field

/-! The raw insertion column is projected before the signed change of
time. The source and its projection use exactly the same depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Filter Network WordJet
open Network.Flow (Frame Tuning)
open Lag.Axis (observable scale)
open TreeJet (late)
open Real (exp)
open scoped Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : Type} {F : Frame κ}
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V)
variable (b : Flow.Mark.Book κ) (E : ℕ → ℕ → List Signal.Mark → X → X → Direction)

def Claim (g : Filter ℕ) (T : ℕ → ℕ) (k : ℕ) : Prop :=
  ∃ δ > (0:ℝ), ∀ᶠ z in late g T, ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 → ∀ c,
    |observable b E z.1 z.2 (scale F 0 z.2) c x y k -
      ∑ a, B.spread (c,a) * ∑ i, B.fold (a,i) *
        observable b E z.1 z.2 (scale F 0 z.2) i x y k| ≤ exp (-δ*z.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
