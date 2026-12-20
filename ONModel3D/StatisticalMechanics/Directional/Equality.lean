module

public import ONModel3D.StatisticalMechanics.Directional.Processing
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! A common recovery kernel gives equality in both data processing
inequalities, ising-ii/random.md, line 32. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open MeasureTheory ProbabilityTheory InformationTheory

theorem information_eq {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) (J : Kernel Y X) [IsMarkovKernel K] [IsMarkovKernel J]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hp : J ∘ₘ (K ∘ₘ P) = P) (hq : J ∘ₘ (K ∘ₘ Q) = Q) :
    klDiv (K ∘ₘ P) (K ∘ₘ Q) = klDiv P Q ∧ tvDist (K ∘ₘ P) (K ∘ₘ Q) = tvDist P Q := by
  refine ⟨le_antisymm (klDiv_comp_right_le P Q K) ?_, le_antisymm (tvDist_comp_le K P Q) ?_⟩
  · simpa only [hp, hq] using klDiv_comp_right_le (K ∘ₘ P) (K ∘ₘ Q) J
  · simpa only [hp, hq] using tvDist_comp_le J (K ∘ₘ P) (K ∘ₘ Q)

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
