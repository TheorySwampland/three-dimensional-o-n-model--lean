module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyChain
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Information

/-! Split a joint law against a reference kernel without imposing absolute continuity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]

theorem split (P : Measure (X × Y)) [IsFiniteMeasure P] (M : Measure X) [IsFiniteMeasure M]
    (η : Kernel X Y) [IsMarkovKernel η] :
    klDiv P (M ⊗ₘ η) = klDiv P.fst M + localKL P η := by
  have e := klDiv_compProd_eq_add P.fst M P.condKernel η
  rw [Measure.disintegrate] at e
  exact e

theorem marginal_le (P : Measure (X × Y)) [IsFiniteMeasure P] (M : Measure X)
    [IsFiniteMeasure M] (η : Kernel X Y) [IsMarkovKernel η] :
    localKL P η ≤ klDiv P (M ⊗ₘ η) := by
  rw [split]
  exact le_add_self

theorem local_pinsker (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (η : Kernel X Y) [IsMarkovKernel η] {d : ℝ} (hd : 0 ≤ d)
    (h : localKL P η ≤ ENNReal.ofReal (d^2 / 2)) :
    (∫ x, tvDist (P.condKernel x) (η x) ∂P.fst) ≤ d := by
  refine Posterior.conditional_variation_le hd ?_
  rw [Measure.disintegrate]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end
