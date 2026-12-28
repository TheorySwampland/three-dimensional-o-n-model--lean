module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.State
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Distance

/-! A neutral word and a separated reflected copy in the infinite free state. The bound is independent of the number of labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory StatisticalMechanics.PhaseDiagram NonGaussian Bridge.Arm
open NonGaussian.Relative.Weak (State)
open Dipole.Label (Far)

namespace Word

variable {I E : Type} [Fintype I] [Fintype E]

def Copy (ν : ProbabilityMeasure (SpinConfiguration 2)) (G : NonGaussian.Bridge.Graph I E)
    (q : I → ℝ) (P : Site → I) (D : Finset Site) (s : ℕ) (C : ℝ) : Prop :=
  ∃ F : Site → Site, Isometry F ∧ (∀ x ∈ D, ∀ y ∈ D, Far s x (F y)) ∧
    (∀ x y, twoPoint ν (F x - F y) = twoPoint ν (x-y)) ∧
    ∀ X Y : List Site, X.length = Y.length → (∀ x ∈ X, x ∈ D) → (∀ y ∈ Y, y ∈ D) →
      (State.ofGraph G q P).read (labels X / labels Y) ^ 2 ≤
        C * Dipole.corr ν (labels (X ++ Y.map F) / labels (Y ++ X.map F))

end Word
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
