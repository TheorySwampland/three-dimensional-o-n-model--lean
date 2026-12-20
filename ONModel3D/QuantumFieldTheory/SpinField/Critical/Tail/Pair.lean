module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Input
public import ONModel3D.StatisticalMechanics.Resampling

/-! Each copy has the original Gibbs update, even when a continuous
test of the other copy is retained in the expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail

open MeasureTheory StatisticalMechanics

variable {N : ℕ+}

structure PairGibbs (β : ℝ) (ρ : ProbabilityMeasure (Layer.Pair N)) : Prop where
  first : ∀ (Λ : Finset Site) (F G : C(SpinConfiguration N,ℝ)),
    (∫ p, F p.1 * G p.2 ∂ρ.toMeasure) =
      ∫ p, resample β Λ F p.1 * G p.2 ∂ρ.toMeasure
  second : ∀ (Λ : Finset Site) (F G : C(SpinConfiguration N,ℝ)),
    (∫ p, F p.1 * G p.2 ∂ρ.toMeasure) =
      ∫ p, F p.1 * resample β Λ G p.2 ∂ρ.toMeasure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail
end
