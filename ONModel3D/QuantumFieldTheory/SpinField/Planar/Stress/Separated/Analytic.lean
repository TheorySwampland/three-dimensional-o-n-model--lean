module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Reference

/-!
# Analyticity from the reference lattice values

Reflection positivity and the reference limits bound the doubled
products. The cut construction then yields analytic regularity with
no further smoothness or width assumptions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped ContDiff


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ} {z : Spacing → Spacing}
    {D : Calibration} {G : ScalarStressKernel 2 (Fin 2)}

theorem ReferenceValue.charts_of_reflection (h : ReferenceValue ν Δ B z D G)
    (hν : IsReflectionPositiveState ν.toMeasure) : ReferenceChart ν Δ B z D :=
  fun _ l => (Transfer.reference_cutFamily hν h l).hasCharts integerMesh_vanishing

/-- The full mixed kernel is real analytic away from coincident points. -/
theorem ReferenceValue.analytic_of_reflection (h : ReferenceValue ν Δ B z D G)
    (hν : IsReflectionPositiveState ν.toMeasure) (n : ℕ) (l : Fin n → Fin 2 ⊕ Tensor) :
    AnalyticOnNhd ℝ (G n l) {y | Function.Injective y} :=
  h.analytic_of_reference (h.charts_of_reflection hν) n l

theorem ReferenceValue.smooth_of_reflection (h : ReferenceValue ν Δ B z D G)
    (hν : IsReflectionPositiveState ν.toMeasure) (n : ℕ) (l : Fin n → Fin 2 ⊕ Tensor) :
    ContDiffOn ℝ ∞ (G n l) {y | Function.Injective y} :=
  fun y hy => (h.analytic_of_reflection hν n l y hy).contDiffAt.contDiffWithinAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
