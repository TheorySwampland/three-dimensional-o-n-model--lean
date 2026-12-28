module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Reading

/-!
# Separated convergence for the calibrated lattice readings

The common comparison estimates supply every lattice chart. The
reference limits determine the analytic mixed kernels, and the
replacement estimate supplies the zero-order values at all widths.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology


open NonGaussian (betaChi)
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B ε C H : ℝ}
    {z : Spacing → Spacing} {D : Calibration} {G : ScalarStressKernel 2 (Fin 2)}
    {a : ℕ → Spacing} {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

/-- All allowed readings satisfy the chart criterion, in particular
the schedules occurring in the basic convergence test. -/
theorem basicChart_of_calibrated (hν : IsFreeBoundaryState betaChi ν) (hw : WallComparison ν)
    (hD : Calibrated ν Δ B z D) (hε : 0 < ε) (hf : ∀ c, FiniteComparison ν Δ c ε C)
    (hs : ∀ c, TemplateStart ν Δ B z c ε H) (hspin : SpinPrediction z) :
    BasicChart ν Δ B z D :=
  fun _ ha _ _ hal _ =>
    (Transfer.reading_cutFamily hν hw hD hε hf hs hspin ha hal).hasCharts ha

/-- All orders, all lattice meshes and all admissible widths, including
arbitrary mixed differences of probe and stress insertions. -/
theorem ReferenceValue.separated_of_calibrated (hv : ReferenceValue ν Δ B z D G)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hD : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε C) (hs : ∀ c, TemplateStart ν Δ B z c ε H)
    (hspin : SpinPrediction z) (hw : WallComparison ν) (ha : Vanishing a) :
    Separated ν Δ B z D (correlations G) a :=
  hv.separated hD (hv.basicValue hν hS h hD hε hf hs hspin hw)
    (basicChart_of_calibrated hν hw hD hε hf hs hspin) ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
