module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Three.Pressure
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Formula

/-! Three-component classification from continuity/small.md, lines 7–21. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Three

open QuantumFieldTheory.SpinField.Critical.Charge

theorem classifies {N : ℕ+} {β : ℝ} (hN : N.val = 3) (hβ : 0 < β) :
    ClassifiesPhases β (maximalPhase (N := N) hβ) := by
  let i : Fin N := ⟨0,by omega⟩
  let j : Fin N := ⟨1,by omega⟩
  let a : Residual i j := ⟨⟨2,by omega⟩,by simp [i,j]⟩
  let : Length.CompactMarginals N β := Quenched.compactMarginals N hβ
  have h : SquareField β i a.val := squareField hN hβ.le (show i ≠ j by simp [i,j]) a
  exact (h.hasMarks (Quenched.formula N hβ)).classification a.property.1.symm (by omega) hβ

end Three

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
