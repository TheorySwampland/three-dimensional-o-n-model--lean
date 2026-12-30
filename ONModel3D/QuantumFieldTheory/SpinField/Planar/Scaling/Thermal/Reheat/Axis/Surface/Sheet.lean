module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Definition

/-! Thermal information costs after a record in two sheets.
The first moment is used at all scales. The higher moment is only
used on scales below the inverse mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet

open MeasureTheory StatisticalMechanics
open Equator.Prior.Sheet (Covered)

def Block : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (β : Length.Band) (n s : ℕ) (o : Site),
    1 ≤ s → move o (box (8*s)) ⊆ box n → ∀ J P Q : Finset Site, J ⊆ box n → Covered 2 1 J →
      P ⊆ move o (box s) → Q ⊆ box n → Disjoint Q (move o (box (2*s))) →
      Disjoint P J → Disjoint Q J → Equator.Prior.cmi (sample β n) J P Q ≤ C

def Moment : Prop :=
  ∃ p C : ℝ, 1 < p ∧ 0 ≤ C ∧ ∀ (β : Length.Band) (n s : ℕ) (o : Site),
    1 ≤ s → (s:ℝ) * Thermal.m β ≤ 1 → move o (box (8*s)) ⊆ box n →
    ∀ J P Q : Finset Site, J ⊆ box n → Covered 2 1 J →
      P ⊆ move o (box s) → Q ⊆ box n → Disjoint Q (move o (box (2*s))) →
      Disjoint P J → Disjoint Q J →
        Integrable (fun σ => |Equator.Prior.point (sample β n) J P Q σ| ^ p)
          (sample β n).toMeasure ∧
        (∫ σ, |Equator.Prior.point (sample β n) J P Q σ| ^ p ∂(sample β n).toMeasure) ≤ C

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet
end
