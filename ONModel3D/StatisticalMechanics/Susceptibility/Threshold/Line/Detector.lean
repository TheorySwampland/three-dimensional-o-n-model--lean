module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Row
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Frame
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Rotation
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window.Difference
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Reading

/-! A distant detector at the final dyadic radius. The reference and
all signed measurements share one normalization and one far observable.
Only the first differences of that observable are needed. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line

open Synchronous Filter

structure Detector (ν : State) (N J : ℕ → ℕ) (U : ℕ → Reading) (F : ℕ → Determinant.Frame)
    (d C : ℝ) : Prop where
  scale : 0 < d
  cost : 0 < C
  far : ∀ᶠ i in atTop, Unit.Scalar (F i).Y ∧
    DependsOn (F i).Y (box (2 * 2^(J i) * N i) : Set Site)ᶜ ∧
    ‖read ν (F i).Y‖ ≤ C ∧
    (∀ j : Fin 3, (N i:ℝ) * ‖read ν (Window.diff [j] (F i).Y)‖ ≤ C) ∧
    d * (Projection.row ν (N i) (U i)).D (J i) ≤ (F i).H

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line
