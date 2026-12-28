module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Smooth.Limit

/-!
# Analyticity and smoothness of the mixed kernels

Only the reference slots on the inverse-integer mesh enter the proof.
The lattice realization criterion itself allows independent choices of
widths for the two cubic types at every insertion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ} {z : Spacing → Spacing}
    {D : Calibration} {G : ScalarStressKernel 2 (Fin 2)} {a : ℕ → Spacing}

/-- Charts of the fixed reference words on one mesh. -/
def ReferenceChart (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) : Prop :=
  ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Difference.HasCharts integerMesh
    (fun k => word ν Δ B z D (integerMesh k) k (referenceSlot ∘ l))

theorem BasicChart.reference (hc : BasicChart ν Δ B z D) : ReferenceChart ν Δ B z D := by
  intro n l
  refine hc integerMesh integerMesh_vanishing n (referenceSlot ∘ l)
    (fun i => allowed_referenceSlot _ _ _) ?_
  intro i c
  simp only [Function.comp_apply]
  cases l i <;> trivial

/-- The lattice values of the reference words, together with the local
chart estimates, determine analytic kernels away from collisions. -/
theorem ReferenceValue.analytic_of_reference (h : ReferenceValue ν Δ B z D G)
    (hc : ReferenceChart ν Δ B z D) (n : ℕ) (l : Fin n → Fin 2 ⊕ Tensor) :
    AnalyticOnNhd ℝ (G n l) {y | Function.Injective y} :=
  fun _ hy => (hc n l).analyticAt
    (fun v => ⟨fun k => meshSite k ∘ v, tendsto_meshConfig v⟩) (h n l) hy

theorem ReferenceValue.analytic (h : ReferenceValue ν Δ B z D G)
    (hc : BasicChart ν Δ B z D) (n : ℕ) (l : Fin n → Fin 2 ⊕ Tensor) :
    AnalyticOnNhd ℝ (G n l) {y | Function.Injective y} :=
  h.analytic_of_reference hc.reference n l

theorem ReferenceValue.smooth (h : ReferenceValue ν Δ B z D G)
    (hc : BasicChart ν Δ B z D) (n : ℕ) (l : Fin n → Fin 2 ⊕ Tensor) :
    ContDiffOn ℝ ∞ (G n l) {y | Function.Injective y} :=
  fun y hy => ((h.analytic hc n l y hy).contDiffAt).contDiffWithinAt

/-- With reference-word convergence the chart criterion needs no separate
smoothness assumption on the continuum kernel. -/
theorem ReferenceValue.separated (h : ReferenceValue ν Δ B z D G)
    (hD : Calibrated ν Δ B z D) (hv : BasicValue ν Δ B z D (correlations G))
    (hc : BasicChart ν Δ B z D) (ha : Vanishing a) :
    Separated ν Δ B z D (correlations G) a :=
  separated_of_value_chart hD (fun n l => h.smooth hc n (continuumLabel ∘ l)) hv hc ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
