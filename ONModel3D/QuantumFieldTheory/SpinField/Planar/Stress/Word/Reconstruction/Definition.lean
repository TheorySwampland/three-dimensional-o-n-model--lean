module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reference

/-! An all-mesh induction predicate for a single list of reference labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
namespace Reconstruction

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology

/-- Reference-word convergence for a specified ordered list of labels. -/
def Reads (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ) (z : Spacing → Spacing)
    (D : Calibration) (G : ScalarStressKernel 2 (Fin 2)) {m : ℕ}
    (u : Fin m → Fin 2 ⊕ Tensor) : Prop :=
  ∀ {a : ℕ → Spacing}, Vanishing a → ∀ (x : ℕ → Fin m → Site) (y : Config 2 m),
    Function.Injective y → Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y) →
    Tendsto (fun k => word ν Δ B z D (a k) k (referenceSlot ∘ u) (x k))
      atTop (𝓝 (G m u y))

/-- A growing leading tensor followed by the fixed reference spectators. -/
def growSlot (A : Tensor) (R : ℕ → ℕ+) {n : ℕ} (l : Fin n → Fin 2 ⊕ Tensor) :
    Fin (n + 1) → Slot :=
  Fin.cons (.tensor A (fun _ => .growing R)) (referenceSlot ∘ l)

end Reconstruction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
