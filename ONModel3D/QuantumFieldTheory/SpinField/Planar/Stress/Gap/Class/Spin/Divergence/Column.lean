module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Multiplet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Definition

/-! The derivative of a quotient insertion in the first slot of a separated word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open scoped Topology ContDiff
open Tower.Charge (charge T weight Empty)
open Grading (Action)



variable {ι E : Type} [AddCommGroup E] [Module ℝ E]

def Translation (H : PointSource.Collection ι) (ρ : E → ι)
    (A : Action E) (L : Submodule ℝ E) : Prop :=
  ∀ x ∈ L, ∀ i : Fin 3, ∀ {m : ℕ} (l : Fin m → ι) {y : Config 2 m} {p : Point 2},
    Function.Injective (Fin.cons p y) →
    fderiv ℝ (fun q : Point 2 => H (m+1) (Fin.cons (ρ x) l) (Fin.cons q y)) p (axis i) =
      -H (m+1) (Fin.cons (ρ (A.P i x)) l) (Fin.cons p y)
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin
end
