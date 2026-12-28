module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Product
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation

/-! Express the reference laws in the coordinates of the central cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open StatisticalMechanics

namespace Block

open NonGaussian

theorem translate_law (z : Site) (r : ℕ) :
    StatisticalMechanics.translate z (law z r) = freeCube r :=
  XY.translate_free_volume betaChi z (box (4*r)) (exterior 0)

theorem law_eq (z : Site) (r : ℕ) :
    law z r = StatisticalMechanics.translate (-z) (freeCube r) := by
  rw [← translate_law z r,translate_add,add_neg_cancel,translate_zero]

theorem integral_law (z : Site) (r : ℕ) {F : Observable} (hf : Measurable F) :
    (∫ σ, F σ ∂(law z r).toMeasure) = ∫ σ, F (shift (-z) σ) ∂(freeCube r).toMeasure := by
  rw [law_eq,StatisticalMechanics.translate,ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_shift _).measurable.aemeasurable hf.aestronglyMeasurable]

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
