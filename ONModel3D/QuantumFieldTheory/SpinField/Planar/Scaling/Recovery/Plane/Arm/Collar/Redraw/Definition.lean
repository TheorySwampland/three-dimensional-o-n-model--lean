module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Forecast.Row

/-! The posterior of a finite record and its conditional redraw error. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open MeasureTheory
open Scaling.Equator.Loop.Time.Light.Wave (rest)

variable {α : Type} [DecidableEq α] {D A X Y : Finset α}
  {I : Type} [DecidableEq I]

/-- The probability of a label conditional on the retained digits. -/
def posterior (μ : ProbabilityMeasure (α → Bool)) (hA : A ⊆ D)
    (f : UniqueCFT.Entropy.Pattern D → I) (i : I) (w : UniqueCFT.Entropy.Pattern D) : ℝ :=
  Hole.Forecast.forecast μ hA (fun v => if f v = i then 1 else 0) (rest A w)

/-- The variation error of redrawing one side conditional on the finite record. -/
def defect (μ : ProbabilityMeasure (α → Bool)) (hX : X ⊆ D) (hY : Y ⊆ D)
    (f : UniqueCFT.Entropy.Pattern D → I) : ℝ :=
  ∑ w : UniqueCFT.Entropy.Pattern D, |UniqueCFT.Entropy.weight μ w - Law.splitWeight μ X Y w *
    (posterior μ hX f (f w) w / posterior μ (Finset.union_subset hX hY) f (f w) w)|

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
