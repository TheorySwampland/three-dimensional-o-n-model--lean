module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Smooth.Limit

/-! Analyticity of every separated magnetic kernel in the specified scaling limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
namespace Transfer

open Critical Critical.Interaction Scaling MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {m : ℕ}

theorem magnetic_analytic (hν : IsReflectionPositiveState ν.toMeasure)
    (h : ∀ n, HasSpinKernelLimit ν z K n) (l : Fin m → Fin 2) :
    AnalyticOnNhd ℝ (K m l) {y | Function.Injective y} := by
  have hc := (magnetic_cutFamily hν h integerMesh_vanishing l).hasCharts integerMesh_vanishing
  exact fun _ hy => hc.analyticAt
    (fun v => ⟨fun k => meshSite k ∘ v, tendsto_meshConfig v⟩)
    (fun x y hi => h m l y hi integerMesh integerMesh_vanishing x) hy

theorem spin_analytic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (l : Fin m → Fin 2) :
    AnalyticOnNhd ℝ (K m l) {y | Function.Injective y} :=
  magnetic_analytic (NonGaussian.Threshold.reflected hν).1
    (spinKernelLimit_of_conformal hν hS h) l

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
