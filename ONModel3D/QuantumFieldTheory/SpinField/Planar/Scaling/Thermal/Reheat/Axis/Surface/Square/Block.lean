module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet

/-! A single estimate on one cube, uniform over the two measured sheets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Square

open StatisticalMechanics

variable (β : ℝ)

/-- The cost of one block after reading parts of two sheets, in a fixed cube. -/
def Blocked (n : ℕ) (C : ℝ) : Prop := ∀ (s : ℕ) (o : QFTModel.ONModel3D.Site),
  1 ≤ s → move o (box (8*s)) ⊆ box n → ∀ J P Q : Finset QFTModel.ONModel3D.Site,
    J ⊆ box n → Equator.Prior.Sheet.Covered 2 1 J → P ⊆ move o (box s) → Q ⊆ box n →
    Disjoint Q (move o (box (2*s))) → Disjoint P J → Disjoint Q J → Equator.Prior.cmi (sample β n) J P Q ≤ C

theorem blocked (h : Sheet.Block) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (β : Length.Band) (n : ℕ), Blocked β n C := h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Square
end
