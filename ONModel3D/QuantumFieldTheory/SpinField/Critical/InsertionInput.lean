module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Moment
public import NonzeroQFT.HankelBump
public import NonzeroQFT.InsertionRowGeometry

/-! Labelled insertion estimates from os/angular.md (2)–(5).
The row constant is chosen before either length. The labels of the
endpoints and of the inserted fields are all allowed to differ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt insertionRowCenter)

variable {N : ℕ+}

def JointSeparatedBound (μ : FieldLaw N) : Prop :=
  ∀ (n : ℕ) (r : ℝ), 0 < r → ∃ C : ℝ, 0 < C ∧
    ∀ (l : Fin n → Fin N) (F : Fin n → RealTest),
      (∀ i, HasCompactSupport ⇑(F i)) → (∀ i x, 0 ≤ F i x) →
      (∀ i, (∫ x, F i x) = 1) →
      (∀ i j, i ≠ j → ∀ x y, F i x ≠ 0 → F j y ≠ 0 → r ≤ dist x y) →
      |∫ ω, ∏ i, ω (componentTest (l i) (F i)) ∂μ.toMeasure| ≤ C

abbrev JointInsertionChainBound (μ : FieldLaw N) : Prop :=
  ∃ (C : ℝ) (D : ℕ → ℝ → ℝ), 0 < C ∧ (∀ k r, 0 < D k r) ∧
    ∀ t : ℝ, 0 < t → ∃ B : ℝ, 1 ≤ B ∧ B ≤ C * (1 + t⁻¹ ^ 3) ∧
    ∀ (m k : ℕ) (r : ℝ), 0 < r → ∀ (l : Fin (m+k) × Fin 2 → Fin N)
      (f F : Fin (m+k) × Fin 2 → RealTest)
      (chain : Fin (2*m) ↪ Fin (m+k) × Fin 2) (origin v : Point 2) (ε : ℝ),
      ‖v‖ = 1 → ε ≤ t/8 →
      (∀ i, IsUnitBumpAt (F (chain i)) (insertionRowCenter origin v t i) ε) →
      (∀ i, HasCompactSupport ⇑(F i)) → (∀ i x, |f i x| ≤ F i x) →
      (∀ i, (∫ x, F i x) = 1) →
      (∀ i, i ∉ Set.range chain → ∀ j ≠ i, ∀ x y, F i x ≠ 0 → F j y ≠ 0 → r ≤ dist x y) →
      |∫ ω, ∏ i, ω (componentTest (l i) (f i)) ∂μ.toMeasure| ≤
        D k r * ((m : ℝ) + 1)^(2*k) * (B * Real.log (Real.exp 1 + m))^m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
