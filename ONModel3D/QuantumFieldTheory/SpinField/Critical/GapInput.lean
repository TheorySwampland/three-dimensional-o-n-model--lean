module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.InsertionInput

/-! The real point-word bound in os/time.md (2). No separate cost
is assigned to a portion of the word already present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)

def JointGapBound {N : ℕ+} (μ : FieldLaw N) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 0 < t →
    ∀ (m : ℕ) (l : Fin (2*m) → Fin N) (f : Fin (2*m) → RealTest)
      (x : Config 2 (2*m)) (i : Fin 3) (ε : ℝ),
      ε ≤ t/8 → (∀ j, IsUnitBumpAt (f j) (x j) ε) →
      (∀ a b, a ≠ b → t ≤ |x a i - x b i|) →
      |∫ ω, ∏ j, ω (componentTest (l j) (f j)) ∂μ.toMeasure| ≤
        (C * (1+t⁻¹ ^ 3) * Real.log (Real.exp 1 + (m:ℝ)))^m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
